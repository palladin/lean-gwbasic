import GWBasic.Proofs.Interactive.Input.Separators

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token Value Variable)
open Packed
open Assignment (name)

variable {m : CPU.State} {gas stop budget : Nat} {xs ys tail : Code} {v : Value} {x : Token}
  {names : List Variable} {endAt : Nat} {zs : Code}

verify_pc L.inputValue .. L.inputValue_8

def allowance (xs ys : Code) := 1420*weight xs + 6*size xs + cost ys

def exitPC (names : List Variable) (ys : Code) : Int64 :=
  if (Spec.fields names ys).isSome then pc%L.lastField_8 else pc%L.redoInput

private theorem skipWrite (mode : m.get .X6 = 63995) (gas : Nat) :
    ∃ t, exec (gas+3) pc%L.inputValue m = exec gas pc%L.fieldEnd t ∧ Frame m t [.X0] := by
  execute_pc L.inputValue .. L.inputValue_8
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,mode,beq_self_eq_true]
  exact ⟨_,rfl,(Frame.refl.put (by decide)).cmp⟩

private theorem validTail {x : Variable} (buf : Buffer stop xs m)
    (pos : m.get .X3 = .ofNat 64 (address stop xs)) (cur : At endAt zs m)
    (edge : Boundary xs tail) (eq : Spec.field ys = some (v,zs)) (gas : Nat) :
    ∃ t, exec (gas+6) pc%L.fieldEnd m = exec gas (exitPC [x] ys) t ∧ Frame m t [.X0,.X27] := by
  obtain ⟨t,run,fr⟩ := lastField buf pos cur edge gas
  refine ⟨t,?_,fr⟩
  rw [exitPC,lastSpec eq]
  cases zs <;> exact run

/-- The complete validation pass is read-only. In particular a good
first field cannot leak into a later retry after a bad final field. -/
theorem validateRow (atPair : PairAt stop endAt xs ys m) (src : Reach xs)
    (parsed : Names xs tail names) (mode : m.get .X6 = 63995)
    (lo : budget+allowance xs ys ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.inputField m = exec g (exitPC names ys) t ∧
      Frame m t pairRegs := by
  induction names generalizing xs ys gas m with
  | nil => exact False.elim (parsed.nonempty rfl)
  | cons x names ih =>
    have positive : 0 < weight xs := by
      have ne : xs ≠ [] := by
        rintro rfl
        obtain ⟨n,e⟩ := parsed.parse
        cases n <;> contradiction
      cases xs with
      | nil => contradiction
      | cons x xs =>
        have := Expression.token_pos x
        simp only [weight,List.map_cons,List.sum_cons]; omega
    unfold allowance at lo
    obtain ⟨a,ds,i,kind,rest,fr,buf,shape,lt,eq,r,_,ptr,read⟩ :=
      pair atPair src parsed (.inl mode)
        (by omega : budget+1420*(weight xs-1)+900+6*size xs+cost ys+520 ≤ gas)
    cases eq
    cases read with
    | @bad g t left step ft fail =>
      rw [exitPC,invalid fail rfl]
      exact ⟨g,t,by omega,step,fr.trans (ft.weaken (by decide))⟩
    | @done g b value zs left step fb ok cur _ =>
      obtain ⟨j,rfl⟩ := splitGas g 3
      have f := fr.trans (fb.weaken (by decide))
      obtain ⟨t,skip,ft⟩ := skipWrite ((f.reg .X6 (by decide)).trans mode) j
      have keep := f.trans (ft.weaken (by decide))
      have prog := buf.keep (ft.mem.trans fb.mem)
      have addr := (ft.reg .X3 (by decide)).trans ((fb.reg _ (by decide)).trans ptr)
      have data := cur.keep ft
      rw [step,skip]
      cases r with
      | last edge =>
        obtain ⟨k,rfl⟩ := splitGas j 6
        obtain ⟨u,last,fu⟩ := validTail (x := name i kind) prog addr data edge ok k
        exact ⟨k,u,by omega,last,keep.trans (fu.weaken (by decide))⟩
      | @more ds rest h =>
        by_cases sep : ∃ tail, zs = .char ',' :: tail
        · obtain ⟨tail,rfl⟩ := sep
          obtain ⟨k,rfl⟩ := splitGas j 9
          obtain ⟨u,more,fu,next⟩ := commas prog addr data k
          have all := keep.trans (fu.weaken (by decide))
          have lower := weight_le (List.suffix_cons (.char ',') ds)
          have smaller := size_le (List.suffix_cons (.char ',') ds)
          have cheap : cost tail ≤ cost (.char ',' :: tail) :=
            Nat.mul_le_mul_left _ (size_le (List.suffix_cons _ _))
          obtain ⟨l,w,fuel,run,fw⟩ := ih next shape.tail h ((all.reg _ (by decide)).trans mode)
            (by unfold allowance; omega : budget+allowance ds tail ≤ k)
          rw [more,run]
          have same : exitPC (name i kind :: names) ys = exitPC names tail := by
            simp [exitPC,moreSpec ok h.nonempty]
          exact ⟨l,w,fuel,by rw [same],all.trans fw⟩
        obtain ⟨k,rfl⟩ := splitGas j 6
        obtain ⟨u,test,fu⟩ := commaTest prog addr data k
        have no : head zs ≠ 44 := mt (head_char (b := 44) data.ok (by decide) (by decide)).mp sep
        rw [test,ite_eq_right no,exitPC,missing ok h.nonempty sep]
        exact ⟨k,u,by omega,rfl,keep.trans (fu.weaken (by decide))⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Input
