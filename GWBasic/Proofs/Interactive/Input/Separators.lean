import GWBasic.Proofs.Interactive.Input.Pair

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Value Variable)
open Packed

variable {m : CPU.State} {stop : Nat} {xs ys tail : Code} {v : Value} {x : Token}
  {names : List Variable} {endAt : Nat}

verify_pc L.fieldEnd .. L.inputDone_8

theorem lastSpec {x : Variable} (h : Spec.field xs = some (v,ys)) :
    Spec.fields [x] xs = if ys = [] then some [(x,v)] else none := by
  rw [Spec.fields,h]
  cases ys <;> rfl

theorem moreSpec {x : Variable} (h : Spec.field xs = some (v,.char ',' :: ys))
    (ne : names ≠ []) :
    Spec.fields (x::names) xs = (Spec.fields names ys).map ((x,v) :: ·) := by
  rw [Spec.fields,h]
  cases names with
  | nil => contradiction
  | cons n ns =>
    cases eq : Spec.fields (n::ns) ys <;> simp [eq]

theorem missing {x : Variable} (h : Spec.field xs = some (v,ys))
    (ne : names ≠ []) (no : ¬∃ rest, ys = .char ',' :: rest) : Spec.fields (x::names) xs = none := by
  rw [Spec.fields,h]
  cases names with
  | nil => contradiction
  | cons =>
    cases ys with
    | nil => rfl
    | cons t ts =>
      have bad : t ≠ .char ',' := fun e => no ⟨ts,by rw [e]⟩
      simp [bad]

abbrev endRegs : List XReg := [.X0,.X3,.X4,.X27]

private theorem separatorTest (buf : Buffer stop xs m)
    (pos : m.get .X3 = .ofNat 64 (address stop xs)) (gas : Nat) :
    ∃ t, exec (gas+4) pc%L.fieldEnd m =
      exec gas (if head xs = 44 then pc%L.fieldEnd_16 else pc%L.lastField) t ∧
      Frame m t [.X0,.X27] := by
  have eq : CPU.widen (head xs) = 44 ↔ head xs = 44 := Scan.byte_eq (b := head xs) (v := 44)
  execute_pc L.fieldEnd .. L.fieldEnd_12
  simp only [get_put,ite_true,read_put,pos,small_mask buf.fits,buf.read,compared_eq,
    Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,eq,ite_not]
  refine ⟨_,rfl,?_⟩
  keep_registers

theorem lastField (buf : Buffer stop xs m) (pos : m.get .X3 = .ofNat 64 (address stop xs))
    (cur : At endAt ys m) (edge : Boundary xs tail) (gas : Nat) :
    ∃ t, exec (gas+6) pc%L.fieldEnd m =
      exec gas (if ys = [] then pc%L.lastField_8 else pc%L.redoInput) t ∧
      Frame m t [.X0,.X27] := by
  have ne : head xs ≠ 44 := by
    cases edge with
    | eol => decide
    | colon | comment => rw [head_cons]; decide
  obtain ⟨a,step,fr⟩ := separatorTest buf pos (gas+2)
  rw [step,ite_eq_right ne]
  execute_pc L.lastField .. L.lastField_4
  have eq : a.get .X1 = 0 ↔ ys = [] := by
    rw [fr.reg _ (by decide),cur.val]
    exact (Scan.byte_eq (b := head ys) (v := 0)).trans (head_zero cur.ok)
  simp only [compared_eq,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,eq,ite_not]
  exact ⟨_,rfl,fr.cmp⟩

theorem commaTest (buf : Buffer stop (.char ',' :: xs) m)
    (pos : m.get .X3 = .ofNat 64 (address stop (.char ',' :: xs)))
    (cur : At endAt ys m) (gas : Nat) :
    ∃ t, exec (gas+6) pc%L.fieldEnd m =
      exec gas (if head ys = 44 then pc%L.fieldEnd_24 else pc%L.redoInput) t ∧
      Frame m t [.X0,.X27] := by
  obtain ⟨a,step,fr⟩ := separatorTest buf pos (gas+2)
  rw [step,head_cons,ite_eq_left (by decide)]
  execute_pc L.fieldEnd_16 .. L.fieldEnd_20
  have eq : a.get .X1 = 44 ↔ head ys = 44 := by
    rw [fr.reg _ (by decide),cur.val]
    exact Scan.byte_eq (b := head ys) (v := 44)
  simp only [compared_eq,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,eq,ite_not]
  exact ⟨_,rfl,fr.cmp⟩

theorem commas (buf : Buffer stop (.char ',' :: xs) m)
    (pos : m.get .X3 = .ofNat 64 (address stop (.char ',' :: xs)))
    (cur : At endAt (.char ',' :: ys) m) (gas : Nat) :
    ∃ t, exec (gas+9) pc%L.fieldEnd m = exec gas pc%L.inputField t ∧
      Frame m t endRegs ∧ PairAt stop endAt xs ys t := by
  obtain ⟨a,step,fr⟩ := commaTest buf pos cur (gas+3)
  rw [step,head_cons,ite_eq_left (by decide)]
  execute_pc L.fieldEnd_24 .. L.fieldEnd_32
  have advance : a.get .X3+1 = .ofNat 64 (address stop xs) := by
    have eq := buf.step
    rw [show (tokenBytes (.char ',')).length = 1 from rfl] at eq
    rw [fr.reg _ (by decide),pos,← eq,BitVec.ofNat_add]; rfl
  have addr := cur.toBuffer.nextPtr cur.ptr rfl
  simp only [get_put,reduceCtorEq,ite_false,fr.reg _ (by decide : XReg.X4 ∉ [XReg.X0,.X27]),
    addr,advance]
  refine ⟨_,rfl,((fr.weaken (by decide)).put (by decide)).put (by decide),
    buf.tail.keep fr.mem,cur.toBuffer.tail.keep fr.mem,?_,?_⟩ <;> simp [get_put]

end GWBasic.Proofs.Interactive.Entry.Flow.Input
