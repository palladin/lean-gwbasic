import GWBasic.Proofs.Text.Expression.Binary.Priority

/-! Every scope admits the same left operand representation at the
start of a shift. Only the instruction count to reach it varies. -/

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


def Shift (w shadow : Spec.Workspace) (env : Runtime) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (dst : Int64) (st : Stack) (n : Nat) (xs : Code)
    (v : Datum) (op : Infix) (gas : Nat) (m : MachineState) :=
  ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs textpc%L.priority_8 t u ∧
    ValueAt st.floor n t u.data v ∧ t.get .X5 = CPU.widen (level op) ∧
    Console.cycle .terminal (gas+46) (.running none m) = Console.cycle .terminal g (.running none u)

theorem shiftPending (h : Top w env shadow r loc lines last dst (st.push top) n xs textpc%L.atomReady s m)
    (val : ValueAt st.floor n s m.data v) (gas : Nat)
    (path : ∀ a : CPU.State, a.get .X1 = CPU.widen (head xs) → a.get .X8 = CPU.widen top → ShiftPath op a) :
    Shift w shadow env r loc lines last dst (st.push top) n xs v op gas m := by
  obtain ⟨q,a,before,ret,tag,x⟩ := Stack.peek h val (gas+39)
  obtain ⟨t,ft,assigned,run⟩ := path q before.cursor.head tag
  obtain ⟨g,u,le,last,kept,y⟩ := before.machine.walk run gas
  exact ⟨g,t,u,le,before.move ft last kept,ret.keep ft kept,assigned,x.trans y⟩

theorem shift (h : Top w env shadow r loc lines last dst st n xs textpc%L.atomReady s m)
    (val : ValueAt st.floor n s m.data v) (scope : Scope st prec)
    (eq : priority (head xs) = CPU.widen (level op)) (le : prec ≤ rank op) (gas : Nat) :
    Shift w shadow env r loc lines last dst st n xs v op gas m := by
  cases scope with
  | outer empty =>
    obtain ⟨t,ft,assigned,run⟩ := Empty.check (b := head xs) (by rw [h.stack.top,empty];rfl) h.cursor.head
    rw [ite_eq_right (present eq)] at run
    obtain ⟨g,u,le,last,kept,y⟩ := h.machine.walk (run.extend (by decide : 37 ≤ 46)) gas
    exact ⟨g,t,u,le,h.move ft last kept,val.keep ft kept,(assigned (present eq)).trans eq,y⟩
  | argument st =>
    apply shiftPending h val gas
    intro a ch tag
    obtain ⟨q,fr,run⟩ := Stack.pendingPath tag (by decide)
    rw [ite_eq_right (by decide : ¬(31 ≤ (0 : UInt8).toNat ∧ (0 : UInt8).toNat < 39))] at run
    exact shiftDefault eq ch run fr
  | sign st b sign => exact shiftPending h val gas fun _ ch t => shiftSign eq ch t sign le
  | group st b tag => exact shiftPending h val gas fun _ ch t => shiftGroup eq ch t tag
  | binary st b tag => exact shiftPending h val gas fun _ ch t => shiftBinary eq ch t tag le

end Binary

end GWBasic.Proofs.Text.Expression
