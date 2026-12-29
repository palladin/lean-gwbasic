import GWBasic.Proofs.Interactive.Expression.Symbols
import GWBasic.Proofs.Interactive.Expression.Top

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Op Value spaces)
open Packed
open Store (tag)

variable {m : CPU.State} {gas stop : Nat} {xs ys : Code} {v : Value} {x : Token} {op : Op}
  {b : UInt8} {a : UInt8} {budget : Nat}

private theorem signTest (b : UInt8) :
    decide (3 ≤ CPU.widen b - 60) = true ↔ ¬ (b = 60 ∨ b = 61 ∨ b = 62) := by
  rw [← relRange]
  cases decide (3 ≤ CPU.widen b - 60) <;> decide

private theorem combine (left : m.get .X8 = CPU.widen a) (right : m.get .X1 = CPU.widen b)
    (prio : m.get .X5 = CPU.widen (priority op)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+7) pc%L.priority_32 m =
      exec g (if CPU.widen (priority op) = 36 ∧ (b = 60 ∨ b = 61 ∨ b = 62) ∧ b ≠ a
        then pc%L.priority_60 else pc%L.pushInfix) t ∧ Frame m t [.X0] := by
  execute_pc L.priority_32 .. L.priority_36
  by_cases rel : CPU.widen (priority op) = 36
  case neg =>
    rw [ite_eq_left (by simp only [compared_eq,prio,Bool.not_eq_true',beq_eq_false_iff_ne]; exact rel),
      ite_eq_right (fun h => rel h.1)]
    exact ⟨gas+5,_,by omega,rfl,Frame.refl.cmp⟩
  rw [ite_eq_right (by simp only [compared_eq,prio,rel]; decide)]
  execute_pc L.priority_40 .. L.priority_48
  simp only [compared_ge,get_compared,get_put,ite_true,right,signTest b,rel,true_and]
  by_cases follows : b = 60 ∨ b = 61 ∨ b = 62
  case neg =>
    rw [ite_eq_left follows,ite_eq_right (fun h => follows h.1)]
    refine ⟨gas+2,_,by omega,rfl,?_⟩
    keep_registers
  simp only [follows,not_true_eq_false,ite_false,true_and]
  execute_pc L.priority_52 .. L.priority_56
  simp only [compared_eq,get_compared,get_put,reduceCtorEq,ite_false,right,left,
    BitVec.shiftLeft_zero,beq_iff_eq,Scan.byte_eq,ne_eq,ite_not]
  refine ⟨gas,_,Nat.le_refl _,rfl,?_⟩
  keep_registers

abbrev readRegs : List XReg := [.X8,.X0] ++ nextRegs

private theorem secondSign (cur : Cursor stop xs m) (left : m.get .X8 = CPU.widen a)
    (prio : m.get .X5 = CPU.widen (priority op)) (sign : Second op a xs ys)
    (shape : Reach xs) (free : spaces xs = xs) (lo : budget + cost xs + 15 ≤ gas) :
    ∃ g t, budget + cost ys ≤ g ∧ exec gas pc%L.priority_32 m = exec g pc%L.pushInfix t ∧
      Frame m t readRegs ∧ t.get .X8 = opWord op ∧ Cursor stop ys t ∧ Reach ys ∧ spaces ys = ys ∧
      (xs = ys ∨ Consumed xs ys) := by
  obtain ⟨k,rfl⟩ := splitGas gas 7
  obtain ⟨g,u,fuel,run,fr⟩ := combine left cur.val prio k
  rw [run]
  cases sign with
  | one single value =>
    unfold combines at single
    rw [ite_eq_right single]
    exact ⟨g,u,by omega,rfl,fr.weaken (by decide),(fr.reg _ (by decide)).trans (left.trans value),
      cur.keep fr,shape,free,.inl rfl⟩
  | @two y zs sym pair value =>
    unfold combines at pair
    rw [head_cons,ite_eq_left pair]
    have used := Consumed.one y zs sym.colon sym.comment sym.quote
    have le := used.skip cur.ok.tail
    obtain ⟨i,rfl⟩ : ∃ i, g = i+5+leading (packed zs)*5+3 := ⟨g-(8+leading (packed zs)*5),by omega⟩
    let v := u.put .X8 (u.get .X8 + u.get .X1)
    have fv : Frame m v [.X8,.X0] := (fr.weaken (by decide)).put (by decide)
    have cv := cur.keep fv
    obtain ⟨t,step,ft,after⟩ := nextCall cv.toBuffer cv.ptr sym.size pc%L.pushInfix i
    change exec _ pc%L.nextChar (v.put .X30 pc%L.pushInfix) = _ at step
    execute_pc L.priority_60 .. L.priority_64
    rw [BitVec.shiftLeft_zero,step]
    refine ⟨i,t,by omega,rfl,(fv.weaken (by decide)).trans (ft.weaken (by decide)),?_,after,
      (shape.tail sym.ordinary).spaces,spaces_twice _,.inr used.spaces⟩
    rw [ft.reg _ (by decide)]
    simp only [v,get_put,ite_true,fr.reg .X8 (by decide),fr.reg .X1 (by decide),left,cur.val,head_cons]
    exact value

theorem readOperator (cur : Cursor stop xs m) (prio : m.get .X5 = CPU.widen (priority op))
    (symbols : Symbols op xs ys) (shape : Reach xs)
    (lo : budget + cost xs ≤ gas) :
    ∃ g t, budget + cost ys + 2900 ≤ g ∧ exec gas pc%L.priority_24 m = exec g pc%L.pushInfix t ∧
      Frame m t readRegs ∧ t.get .X8 = opWord op ∧ Cursor stop ys t ∧ Reach ys ∧ spaces ys = ys ∧
      Consumed xs ys := by
  cases symbols with
  | @first x xs ys sym _ next =>
    have used := Consumed.one x xs sym.colon sym.comment sym.quote
    have le := used.skip cur.ok.tail
    obtain ⟨k,rfl⟩ : ∃ k, gas = k+5+leading (packed xs)*5+3 := ⟨gas-(8+leading (packed xs)*5),by omega⟩
    let a := m.put .X8 (m.get .X1)
    have fa : Frame m a [.X8] := Frame.refl.put (by decide)
    have ca := cur.keep fa
    obtain ⟨u,step,fu,after⟩ := nextCall ca.toBuffer ca.ptr sym.size pc%L.priority_32 k
    change exec _ pc%L.nextChar (a.put .X30 pc%L.priority_32) = _ at step
    have left : u.get .X8 = CPU.widen (tag x) := by
      rw [fu.reg _ (by decide)]
      simp [a,get_put,cur.val,head_cons]
    have fr : Frame m u readRegs := (fa.weaken (by decide)).trans (fu.weaken (by decide))
    obtain ⟨g,t,fuel,run,ft,oper,ct,sh,free,used'⟩ :=
      secondSign after left ((fr.reg _ (by decide)).trans prio) next
        (shape.tail sym.ordinary).spaces (spaces_twice _) (by omega : budget+2900+cost (spaces xs)+15 ≤ k)
    execute_pc L.priority_24 .. L.priority_28
    rw [step,run]
    refine ⟨g,t,by omega,rfl,fr.trans ft,oper,ct,sh,free,?_⟩
    rcases used' with eq | more
    · rw [← eq]; exact used.spaces
    exact used.spaces.trans more

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
