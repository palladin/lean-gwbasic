import GWBasic.Proofs.Text.Expression.Correct
import GWBasic.Proofs.Text.Control.Marker

/-! A statement cursor between expressions. Temporary slots are counted across consecutive arguments. -/

namespace GWBasic.Proofs.Text.Evaluation

open Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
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

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}


structure Focus (w : Spec.Workspace) (env : Runtime) (shadow : Spec.Workspace)
    (r : Fragment) (loc : Option Nat) (lines : List Spec.Line) (last n : Nat)
    (xs : Code) (pc : Int64) (s : CPU.State) (m : MachineState) : Prop where
  ok : CodeOK r.encoded.body
  input : Input r xs
  source : SourceAt w shadow r s loc lines last
  active : Active w env shadow loc lines pc s m
  cursor : Cursor last (packed xs) s
  counter : Count m.data n
  capacity : n + (args xs).length ≤ 255

theorem focus {st : Stack} (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (sp : st.sp = 262144 := by rfl) :
    Focus w env shadow r loc lines last n xs pc s m :=
  ⟨h.ok,h.input,h.source,by rw [←sp];exact h.active,h.cursor,h.counter,h.capacity⟩

namespace Focus

theorem machine (h : Focus w env shadow r loc lines last n xs pc s m) : At n pc s m :=
  ⟨h.active.here.rep,Temps.Area.live h.active h.counter⟩

theorem move (h : Focus w env shadow r loc lines last n xs pc s m)
    (fr : Frame s t rs) (after : At n dst t u) (kept : CPU.PreservesUpper m.data u.data)
    (save : ∀ r ∈ [XReg.X1,.X4,.X9,.X10,.X11,.X12,.X13,.X24],r ∉ rs := by decide) :
    Focus w env shadow r loc lines last n xs dst t u :=
  ⟨h.ok,h.input,h.source.keep fr (save _ (by decide)) (save _ (by decide)) (save _ (by decide)),
    (Kept.upper (n:=n) kept).active fr h.active after (save _ (by decide)) (save _ (by decide))
      (save _ (by decide)) (save _ (by decide)) (save _ (by decide)) (save _ (by decide)),
    keep h.cursor fr (save _ (by decide)) (save _ (by decide)),after.area.count,h.capacity⟩

theorem update
    (h : Focus w env shadow r loc lines last n xs pc s m)
    (fr : Frame s t rs) (after : At n dst t u) (kept : CPU.PreservesUpper m.data u.data)
    (col : Nat) (bound : col ≤ 80) (pos : t.get .X13 = .ofNat 64 col)
    (save : ∀ r ∈ [XReg.X1,.X4,.X9,.X10,.X11,.X12,.X24],r ∉ rs := by decide) :
    Focus w (env.move col bound) shadow r loc lines last n xs dst t u := by
  have live := h.active.move fr after.rep kept (save _ (by decide)) (save _ (by decide))
  exact ⟨h.ok,h.input,h.source.keep fr (save _ (by decide)) (save _ (by decide)) (save _ (by decide)),
    ⟨live,h.active.origin.keep (fr.reg _ (save _ (by decide))) (fr.reg _ (save _ (by decide)))
      (fr.reg _ (save _ (by decide))),pos,h.active.frames.same fr.mem⟩,
    keep h.cursor fr (save _ (by decide)) (save _ (by decide)),after.area.count,h.capacity⟩

theorem beginArgs (ok : CodeOK r.encoded.body) (input : Input r (spaces xs)) (tokens : Tokens xs)
    (src : SourceAt w shadow r s loc lines last) (h : Active w env shadow loc lines pc s m)
    (cur : Cursor last (b::packed xs) s) (scratch : Count m.data 0)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar (s.put .X30 dst.toUInt64.toBitVec)))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Focus w env shadow r loc lines last 0 (spaces xs) dst t u ∧
      Console.cycle .terminal (gas+skipCost xs) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have a : At 0 pc s m := ⟨h.here.rep,Temps.Area.live h scratch⟩
  obtain ⟨t,u,fr,last',c,kept,eq⟩ := a.next tokens cur bl gas plain
  exact ⟨t,u,⟨ok,input,src.keep fr,(Kept.upper (n:=0) kept).active fr h last',c,last'.area.count,
    by simpa using input.length⟩,eq⟩

theorem advance (h : Focus w env shadow r loc lines last n (.char c::xs) pc s m)
    (input : Input r (spaces xs)) (used : Consumed (.char c::xs) (spaces xs))
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar (s.put .X30 dst.toUInt64.toBitVec)))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Frame s t nextRegs ∧ Focus w env shadow r loc lines last n (spaces xs) dst t u ∧
      Console.cycle .terminal (gas+skipCost xs) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨t,u,fr,last',cur,kept,eq⟩ := h.machine.next h.input.toTail.toTokens.tail
    (b:=c.toNat.toUInt8) h.cursor bl gas plain
  exact ⟨t,u,fr,⟨h.ok,input,h.source.keep fr,(Kept.upper (n:=n) kept).active fr h.active last',
    cur,last'.area.count,by have := h.capacity;have := used.shorter;omega⟩,eq⟩

end Focus

end GWBasic.Proofs.Text.Evaluation
