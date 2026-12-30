import GWBasic.Proofs.Text.Expression.Caller
import GWBasic.Proofs.Text.Expression.Length
import GWBasic.Proofs.Text.Expression.Entry
import GWBasic.Proofs.Text.Expression.Empty
import GWBasic.Proofs.Text.Expression.Delimiter
import GWBasic.Proofs.Text.Control.Failure

/-! Common invariant for a top-level operand. The live statement and
its continuation are preserved as the expression consumes tokens. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}


/-- Frames for pending expressions. Nested evaluations can allocate strings
after the saved operands. Those earlier slots must survive until the pop. -/
structure Stack where
  bytes : List UInt8 := []
  /-- Instruction budget for unwinding frames, independent of the operand width. -/
  credit : Nat := 0
  floor : Nat := 0
  saved : List (Word × String) := []
  sp : Nat := 262144
  slots : List (Nat × Word) := []
  caller : Caller := {}

/-- A nested argument may use the memory below SP. Older frames contain
return addresses and operands that must still be there when it returns. -/
structure Stack.Native (sp : Nat) (slots : List (Nat × Word)) (d : MachineData) : Prop where
  lower : 196608 ≤ sp
  upper : sp ≤ 262144
  aligned : sp % 16 = 0
  saved : ∀ i value, (i,value) ∈ slots → sp ≤ i ∧ i+8 ≤ 262144 ∧
    Mem.loadBytes d.dmem (.ofNat 64 i) 8 = some (value.toBytes 8)

theorem Stack.Native.keep {sp slots} {e : MachineData}
    (h : Native sp slots d) (k : Kept n d e) : Native sp slots e := by
  refine ⟨h.lower,h.upper,h.aligned,?_⟩
  intro i v mem
  obtain ⟨lo,hi,read⟩ := h.saved i v mem
  have := h.lower
  refine ⟨lo,hi,?_⟩
  rw [k.memory] <;> first | exact read | rw [BitVec.toNat_ofNat];omega

def Stack.push (st : Stack) (b : UInt8) : Stack :=
  {st with bytes := st.bytes ++ [b], credit := st.credit + 650}

structure Stack.Live (st : Stack) (n : Nat) (s : CPU.State) (d : MachineData) : Prop where
  bytes : bytesAt s 64000 st.bytes
  top : s.get .X6 = .ofNat 64 (64000 + st.bytes.length)
  floor : st.floor ≤ n
  saved : ∀ (i : Word) (str : String), (i,str) ∈ st.saved →
    i.toNat < st.floor ∧ StringAt d i str
  native : Stack.Native st.sp st.slots d

variable {st : Stack}

theorem Stack.Live.keep {e : MachineData} {rs : List XReg} (h : st.Live n s d)
    (fr : Frame s t rs) (upper : Kept n d e) (le : n ≤ a)
    (sp : XReg.X6 ∉ rs := by decide) : st.Live a t e := by
  refine ⟨h.bytes.same fr.mem,(fr.reg _ sp).trans h.top,Nat.le_trans h.floor le,?_,h.native.keep upper⟩
  intro i str mem
  obtain ⟨lt,slot⟩ := h.saved i str mem
  exact ⟨lt,upper.string (Nat.lt_of_lt_of_le lt h.floor) slot⟩

/-- Each infix frame consumes at least two source tokens for at most
eleven bytes. The formatting scratch area begins at 65408. -/
def Stack.room (st : Stack) (xs : Code) :=
  2 * st.bytes.length + 11 * (args xs).length ≤ 11 * 255

theorem Stack.limit (h : st.room xs) : 64000 + st.bytes.length ≤ 65402 := by
  unfold Stack.room at h;omega

structure Top (w : Spec.Workspace) (env : Runtime) (shadow : Spec.Workspace)
    (r : Fragment) (loc : Option Nat) (lines : List Spec.Line) (last : Nat) (dst : Int64)
    (st : Stack) (n : Nat) (xs : Code) (pc : Int64) (s : CPU.State) (m : MachineState) : Prop where
  ok : CodeOK r.encoded.body
  input : Input r xs
  source : SourceAt w shadow r s loc lines last
  active : Active w env shadow loc lines pc s m st.sp
  cursor : Cursor last (packed xs) s
  counter : Count m.data n
  capacity : n + (args xs).length ≤ 255
  stack : st.Live n s m.data
  room : st.room xs
  link : CPU.returnPC s .X28 = dst
  depth : 196608 + 256 + 128 * (args xs).length ≤ st.sp
  saved : st.caller.Live env s m.data

namespace Top

variable {next : Int64} {rs : List XReg}

theorem machine (h : Top w env shadow r loc lines last dst st n xs pc s m) : At n pc s m :=
  ⟨h.active.here.rep,Temps.Area.live h.active h.counter⟩

theorem advance (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (fr : Frame s t rs) (after : At a next t u) (kept : Kept n m.data u.data)
    (input : Input r ys) (cur : Cursor last (packed ys) t) (cap : a + (args ys).length ≤ 255)
    (curr : XReg.X9 ∉ rs := by decide) (limit : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (base : XReg.X10 ∉ rs := by decide) (column : XReg.X13 ∉ rs := by decide)
    (sp : XReg.X6 ∉ rs := by decide) (ret : XReg.X28 ∉ rs := by decide)
    (count : n ≤ a := by omega) (len : (args ys).length ≤ (args xs).length := by omega)
    (two : XReg.X2 ∉ rs ∨ st.caller.two = none := by first | exact .inl (by decide) | exact .inr rfl) :
    Top w env shadow r loc lines last dst st a ys next t u :=
  ⟨h.ok,input,h.source.keep fr base mode number,
    kept.active fr h.active after curr limit mode number base column,cur,after.area.count,cap,
    h.stack.keep fr kept count sp,by have := h.room;unfold Stack.room at *;omega,
    by unfold CPU.returnPC;rw [fr.reg _ ret];exact h.link,by have := h.depth;omega,
    h.saved.frame fr (.kept kept) two⟩

theorem move (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (fr : Frame s t rs) (after : At n next t u) (kept : CPU.PreservesUpper m.data u.data)
    (curr : XReg.X9 ∉ rs := by decide) (limit : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (base : XReg.X10 ∉ rs := by decide) (column : XReg.X13 ∉ rs := by decide)
    (sp : XReg.X6 ∉ rs := by decide) (ret : XReg.X28 ∉ rs := by decide)
    (ptr : XReg.X4 ∉ rs := by decide) (val : XReg.X1 ∉ rs := by decide)
    (two : XReg.X2 ∉ rs ∨ st.caller.two = none := by first | exact .inl (by decide) | exact .inr rfl) :
    Top w env shadow r loc lines last dst st n xs next t u :=
  h.advance fr after (.upper kept) h.input (keep h.cursor fr ptr val)
    h.capacity curr limit mode number base column sp ret (two:=two)

theorem enter (ok : CodeOK r.encoded.body) (input : Input r xs) (src : SourceAt w shadow r s loc lines last)
    (active : Active w env shadow loc lines pc s m) (cur : Cursor last (packed xs) s)
    (scratch : Mem.loadBytes m.data.dmem 65944 8 = some Zero.bytes)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.atom (s.put .X30 dst.toUInt64.toBitVec)))
    (plain : pc ≠ ImageIndex.pollPC) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last dst {} 0 xs textpc%L.unary t u ∧ Init t ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have h : At 0 pc s m := ⟨active.here.rep,Temps.Area.live active scratch⟩
  obtain ⟨t,u,fr,last,init,empty,ret,upper,eq⟩ := Temps.enter h bl gas plain
  exact ⟨t,u,⟨ok,input,src.keep fr,(Kept.upper (n := 0) upper).active fr active last,keep cur fr,
    last.area.count,by simpa using input.length,⟨bytesAt.nil,empty,by decide,by simp,
      ⟨by decide,by decide,rfl,by simp⟩⟩,
    by have := input.length;change 2 * 0 + 11 * (args xs).length ≤ 11 * 255;omega,ret,
    by have := input.length;change 196608 + 256 + 128 * (args xs).length ≤ 262144;omega,Caller.empty⟩,init,eq⟩

end Top


end GWBasic.Proofs.Text.Expression
