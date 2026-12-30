import GWBasic.Proofs.Text.Expression.Binary.Order

/-! Trace the lookahead through the priority comparison. The push
starts at priority_8 with the selected level in X5. -/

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

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Binary

open Spec (Op Relation)
open Spec.Expression (infix? Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)
open Interactive.Entry.Flow (head_cons size_cons)
variable {op : Infix} {zs tail : Code} {x y : Token}

open Stack (regs)
variable {ch top : UInt8}


def ShiftPath (op : Infix) (s : CPU.State) :=
  ∃ t, Frame s t regs ∧ t.get .X5 = CPU.widen (level op) ∧
    Path 39 textpc%L.atomReady_28 s textpc%L.priority_8 t

theorem shiftDefault (eq : priority ch = CPU.widen (level op)) (ht : s.get .X1 = CPU.widen ch)
    (start : Path 6 textpc%L.atomReady_28 s textpc%L.noPending t) (fr : Frame s t []) :
    ShiftPath op s := by
  obtain ⟨q,fq,tag,run⟩ := Stack.noPending ((fr.reg _ (by decide)).trans ht)
  rw [ite_eq_right (present eq)] at run
  exact ⟨q,(fr.weaken (by decide)).trans fq,(tag (present eq)).trans eq,start.add run⟩

theorem shiftSign (eq : priority ch = CPU.widen (level op)) (ht : s.get .X1 = CPU.widen ch)
    (tag : s.get .X8 = CPU.widen top) (sign : top = 43 ∨ top = 45) (le : 8 ≤ rank op) :
    ShiftPath op s := by
  obtain ⟨q,fr,run⟩ := Stack.signPath tag sign ht
  rw [ite_eq_left (above eq le)] at run
  exact shiftDefault eq ht (run.extend (by decide)) fr

theorem shiftGroup (eq : priority ch = CPU.widen (level op)) (ht : s.get .X1 = CPU.widen ch)
    (tag : s.get .X8 = CPU.widen top) (sign : Stack.group top) : ShiftPath op s := by
  have facts : top.toNat < 43 ∧ ¬(31 ≤ top.toNat ∧ top.toNat < 39) := by
    rcases sign with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨q,fr,run⟩ := Stack.pendingPath tag facts.1
  rw [ite_eq_right facts.2] at run
  exact shiftDefault eq ht run fr

theorem shiftBinary (eq : priority ch = CPU.widen (level op)) (ht : s.get .X1 = CPU.widen ch)
    (tag : s.get .X8 = CPU.widen top) (levelOK : 31 ≤ top.toNat ∧ top.toNat < 39)
    (le : precedence top.toNat + 1 ≤ rank op) : ShiftPath op s := by
  obtain ⟨a,fr,start⟩ := Stack.pendingPath tag (by omega)
  rw [ite_eq_left levelOK] at start
  obtain ⟨q,fq,tag,run⟩ := Incoming.decideNext ((fr.reg _ (by decide)).trans ht)
    ((fr.reg _ (by decide)).trans tag)
  rw [stronger eq levelOK le] at run
  exact ⟨q,(fr.weaken (by decide)).trans (fq.weaken (by decide)),
    (tag (present eq)).trans eq,(start.add run).extend (by decide)⟩

end Binary

end GWBasic.Proofs.Text.Expression
