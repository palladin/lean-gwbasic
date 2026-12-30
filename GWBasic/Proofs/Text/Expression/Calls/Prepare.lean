import GWBasic.Proofs.Text.Expression.Calls.Initialize
import GWBasic.Proofs.Text.Expression.Pushed

/-! Account for the two links and the zero delimiter before starting a recursive parse. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor)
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

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Calls
open Interactive.Entry (Scratch get_write)
variable {next : Int64} {rs : List XReg}


theorem relink {target : Int64}
    (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (fr : Frame s t rs) (after : At n next t u) (kept : CPU.PreservesUpper m.data u.data)
    (link : CPU.returnPC t .X28 = target)
    (curr : XReg.X9 ∉ rs := by decide) (limit : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (base : XReg.X10 ∉ rs := by decide) (column : XReg.X13 ∉ rs := by decide)
    (sp : XReg.X6 ∉ rs := by decide) (ptr : XReg.X4 ∉ rs := by decide)
    (val : XReg.X1 ∉ rs := by decide) (two : XReg.X2 ∉ rs := by decide) :
    Top w env shadow r loc lines last target st n xs next t u :=
  ⟨h.ok,h.input,h.source.keep fr base mode number,
    (Kept.upper (n := n) kept).active fr h.active after curr limit mode number base column,
    keep h.cursor fr ptr val,after.area.count,h.capacity,
    h.stack.keep fr (.upper kept) (Nat.le_refl _) sp,h.room,link,h.depth,h.saved.keep (fr.reg _ two) (.upper kept) (.same fr.mem)⟩

theorem mark (h : Top w env shadow r loc lines last dst st n xs textpc%L.argument_4 s m)
    (room : (st.push 0).room xs) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last dst (st.push 0) n xs textpc%L.unary t u ∧ Init t ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let i := 64000 + st.bytes.length
  have fit : i < 65536 := by have := Stack.limit h.room;unfold i;omega
  obtain ⟨t,u,fr,last',init,ptr,upper,eq⟩ := startOperand h.machine h.stack.top fit gas
  have update : Stack.Preserved s (s.write (.ofNat 64 i) 0) :=
    ⟨fun buf hi => buf.write (by omega) fit (.inr (by unfold i;omega)),fun _ _ => rfl⟩
  have preserved := update.trans (.frame fr)
  have k := Kept.upper (n := n) upper
  refine ⟨t,u,⟨h.ok,h.input,Stack.source h.source preserved,Stack.active h.active preserved last' k,?_,
    last'.area.count,h.capacity,⟨(h.stack.bytes.push fit 0).same fr.mem,?_,h.stack.floor,?_,
      h.stack.native.keep k⟩,room,?_,h.depth,h.saved.keep (fr.reg .X2 (by decide)) (.upper upper) (.scratch preserved)⟩,init,eq⟩
  · have cur := h.cursor
    refine ⟨cur.fits,cur.size,(update.low cur.data ?_).same fr.mem,
      (fr.reg _ (by decide)).trans cur.ptr,(fr.reg _ (by decide)).trans cur.head⟩
    have := Stack.boundary h
    have := cur.size
    rw [List.length_append,List.length_singleton]
    omega
  · rw [ptr];simp [Stack.push,Nat.add_assoc]
  · intro j str mem
    obtain ⟨lt,slot⟩ := h.stack.saved j str mem
    exact ⟨lt,slot.keep upper⟩
  · unfold CPU.returnPC;rw [preserved.reg _ (by decide)];exact h.link

theorem prepare (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (room : (st.push 0).room xs)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.argument (s.put .X30 next.toUInt64.toBitVec)))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Top w env shadow r loc lines last next (st.push 0) n xs textpc%L.unary t u ∧ Init t ∧
      Console.cycle .terminal (gas+9) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,b,fr,after,link,upper,start⟩ := jump h.machine bl (gas+7) plain
  obtain ⟨t,u,top,init,step⟩ := mark (relink h fr after upper link) room gas
  exact ⟨t,u,top,init,start.trans step⟩

end GWBasic.Proofs.Text.Expression.Calls
