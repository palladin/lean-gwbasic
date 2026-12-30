import GWBasic.Proofs.Text.Expression.Pending

/-! Follow a completed nested expression through the precedence test
and pop the tag belonging to this level of the evaluator. -/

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


open Interactive.Entry (Scratch get_write byte_widen)
open Control.Path (exec more nextRegs)
variable {st : Stack} {b : UInt8} {next : Int64}

namespace Stack

open Interactive.Entry (compared compared_ge compared_eq get_compared read_compared read_put)

abbrev regs : List XReg := [.X0,.X5,.X8]

inductive Closes (b : UInt8) (xs : Code) : Prop
  | sign (tag : b = 43 ∨ b = 45) (noPower : head xs ≠ 94)
  | group (tag : b = 40 ∨ b = 2 ∨ b = 4 ∨ b = 8) (done : Incoming.priority (head xs) = 39)

theorem noPending {c : UInt8} (ch : s.get .X1 = CPU.widen c) :
    ∃ t, Frame s t regs ∧ (Incoming.priority c ≠ 39 → t.get .X5 = Incoming.priority c) ∧
      Path 33 textpc%L.noPending s
        (if Incoming.priority c = 39 then textpc%L.popOperator else textpc%L.priority_8) t := by
  let a := s.put .X8 39
  have fa : Frame s a regs := Frame.refl.put (by decide)
  have first : Path 1 textpc%L.noPending s textpc%L.incoming a := Path.step (textstep%Empty.L.noPending s)
  obtain ⟨t,keep,tag,second⟩ := Incoming.decideNext ((fa.reg _ (by decide)).trans ch)
    (show a.get .X8 = 39 by simp [a,get_put])
  have eq : ∀ b : UInt8, Incoming.next b 39 =
      if Incoming.priority b = 39 then textpc%L.popOperator else textpc%L.priority_8 := by decide +kernel
  rw [eq] at second
  exact ⟨t,fa.trans (keep.weaken (by decide)),tag,first.add second⟩

theorem closing (test : Closes b xs) (tag : s.get .X8 = CPU.widen b)
    (ch : s.get .X1 = CPU.widen (head xs)) :
    ∃ t, Frame s t regs ∧ Path 39 textpc%L.atomReady_28 s textpc%L.popOperator t := by
  cases test with
  | sign sign no =>
    obtain ⟨t,fr,path⟩ := signPath tag sign ch
    rw [ite_eq_right no] at path
    exact ⟨t,fr.weaken (by decide),path.extend (by decide)⟩
  | group group done =>
    have facts : b.toNat < 43 ∧ ¬(31 ≤ b.toNat ∧ b.toNat < 39) := by
      rcases group with rfl|rfl|rfl|rfl <;> decide
    obtain ⟨a,fr,path⟩ := pendingPath tag facts.1
    rw [ite_eq_right facts.2] at path
    obtain ⟨t,ft,_,rest⟩ := noPending ((fr.reg _ (by decide)).trans ch)
    rw [ite_eq_left done] at rest
    exact ⟨t,(fr.weaken (by decide)).trans ft,path.add rest⟩

theorem unwind (h : Top w env shadow r loc lines last dst (st.push b) n xs textpc%L.atomReady s m)
    (val : ValueAt st.floor n s m.data v) (test : Closes b xs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs textpc%L.popOperator_28 t u ∧
      ValueAt st.floor n t u.data v ∧ t.get .X8 = CPU.widen b ∧
      Console.cycle .terminal (gas+53) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,d,top,ret,tag,x⟩ := peek h val (gas+7+39)
  obtain ⟨q,fq,path⟩ := closing test tag top.cursor.head
  obtain ⟨k,z,le,atZ,kept,y⟩ := top.machine.walk path (gas+7)
  have nonzero : b ≠ 0 := by
    cases test with
    | sign a _ => rcases a with rfl|rfl <;> decide
    | group a _ => rcases a with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨g,rfl⟩ := splitGas k 7
  obtain ⟨t,u,out,held,op,eq⟩ := pop (top.move fq atZ kept) (ret.keep fq kept) g
  rw [ite_eq_right nonzero] at out
  exact ⟨g,t,u,by omega,out,held,op,(x.trans y).trans eq⟩

end Stack

end GWBasic.Proofs.Text.Expression
