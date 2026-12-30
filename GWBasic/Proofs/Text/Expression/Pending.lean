import GWBasic.Proofs.Text.Expression.Pop

/-! Inspect a pending operator without taking it off the stack.
A sign defers to the following power. A closing group admits all
binary operators and stops on a delimiter. -/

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

theorem peek (h : Top w env shadow r loc lines last dst (st.push b) n xs textpc%L.atomReady s m)
    (val : ValueAt st.floor n s m.data v) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last dst (st.push b) n xs textpc%L.atomReady_28 t u ∧
      ValueAt st.floor n t u.data v ∧ t.get .X8 = CPU.widen b ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have room := h.room
  simp only [Stack.room,Stack.push,List.length_append,List.length_singleton] at room
  have ptr : s.get .X6 = .ofNat 64 (64000+st.bytes.length+1) := by
    rw [h.stack.top];simp [Stack.push,Nat.add_assoc]
  obtain ⟨_,byte⟩ := bytesAt.append.mp h.stack.bytes
  obtain ⟨t,run,fr,op⟩ := peekTop ptr (by omega) (by omega) (bytesAt.cons.mp byte).1 0
  obtain ⟨u,last,k,eq⟩ := h.machine.path run gas
  exact ⟨t,u,h.move fr last k,val.keep fr k,op,eq⟩

theorem signPath {c : UInt8} (tag : s.get .X8 = CPU.widen b) (sign : b = 43 ∨ b = 45)
    (ch : s.get .X1 = CPU.widen c) :
    ∃ t, Frame s t [] ∧ Path 5 textpc%L.atomReady_28 s
      (if c = 94 then textpc%L.noPending else textpc%L.popOperator) t := by
  let a := compared s .X8 43
  have ge : a.ge = true := by
    simp only [a,compared_ge,tag]
    rcases sign with rfl|rfl <;> decide
  have p := (Path.step (textstep%L.atomReady_28 s)).add (Path.step (textstep%L.atomReady_32 a))
  rw [ge,ite_eq_right (by decide : (!true) ≠ true)] at p
  let d := compared a .X1 94
  have q := (p.add (Path.step (textstep%L.atomReady_36 a))).add (Path.step (textstep%L.atomReady_40 d))
  have eq : d.equal = true ↔ c = 94 := by
    simp only [d,a,compared_eq,get_compared,ch,beq_iff_eq]
    exact Interactive.Entry.Scan.byte_eq (v := 94)
  by_cases power : c = 94
  · rw [eq.mpr power,ite_eq_right (by decide : (!true) ≠ true)] at q
    rw [ite_eq_left power]
    exact ⟨d,Frame.refl.cmp.cmp,q.add (Path.step (textstep%L.atomReady_44 d))⟩
  · rw [ite_eq_left (by cases e : d.equal with
        | false => rfl
        | true => exact False.elim (power (eq.mp e)))] at q
    rw [ite_eq_right power]
    exact ⟨d,Frame.refl.cmp.cmp,q.extend (by decide)⟩

theorem pendingPath (tag : s.get .X8 = CPU.widen b) (lo : b.toNat < 43) :
    ∃ t, Frame s t [] ∧ Path 6 textpc%L.atomReady_28 s
      (if 31 ≤ b.toNat ∧ b.toNat < 39 then textpc%L.incoming else textpc%L.noPending) t := by
  let a := compared s .X8 43
  have above (x : Word) : x ≤ s.get .X8 ↔ x.toNat ≤ b.toNat := by
    rw [tag,BitVec.le_def];simp [CPU.widen]
  have lt : (!a.ge) = true := by
    simp only [a,compared_ge,Bool.not_eq_true',decide_eq_false_iff_not,above]
    exact Nat.not_le.mpr lo
  have p := (Path.step (textstep%L.atomReady_28 s)).add (Path.step (textstep%L.atomReady_32 a))
  rw [ite_eq_left lt] at p
  let d := compared a .X8 31
  have q := (p.add (Path.step (textstep%L.pendingPriority a))).add (Path.step (textstep%L.pendingPriority_4 d))
  have low : (!d.ge) = true ↔ b.toNat < 31 := by
    simp only [d,a,compared_ge,get_compared,Bool.not_eq_true',decide_eq_false_iff_not,above,Nat.not_le]
    rfl
  by_cases small : b.toNat < 31
  · rw [ite_eq_left (low.mpr small)] at q
    rw [ite_eq_right (by omega : ¬(31 ≤ b.toNat ∧ b.toNat < 39))]
    exact ⟨d,Frame.refl.cmp.cmp,q.extend (by decide)⟩
  rw [ite_eq_right (mt low.mp small)] at q
  let e := compared d .X8 39
  have j := (q.add (Path.step (textstep%L.pendingPriority_8 d))).add
    (Path.step (textstep%L.pendingPriority_12 e))
  have high : (!e.ge) = true ↔ b.toNat < 39 := by
    simp only [e,d,a,compared_ge,get_compared,Bool.not_eq_true',decide_eq_false_iff_not,above,Nat.not_le]
    rfl
  simp only [high] at j
  simp only [and_iff_right (by omega : 31 ≤ b.toNat)]
  exact ⟨e,Frame.refl.cmp.cmp.cmp,j⟩

end Stack

end GWBasic.Proofs.Text.Expression
