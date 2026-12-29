import GWBasic.Proofs.Interactive.Division.Compute
import GWBasic.Proofs.Interactive.Conversion.Calls
import GWBasic.Proofs.Interactive.Addition.Promote

namespace GWBasic.Proofs.Interactive.Entry.Arithmetic.IntDivision

open GWBasic.Core GWBasic.AArch64
open Spec (Value)
open Spec.MBF Packed

variable {s : CPU.State} {gas n : Nat} {l r : Value} {a : Int16} {rem : Bool}

private theorem first : Conversion.Calls pc%L.intDivide_8 pc%L.intDivide_12 pc%L.intDivide_16 :=
  ⟨fun _ _ => more (step%L.intDivide_8 _),fun _ _ => more (step%L.intDivide_12 _)⟩

private theorem last : Conversion.Calls pc%L.intDivide_56 pc%L.intDivide_60 pc%L.intDivide_64 :=
  ⟨fun _ _ => more (step%L.intDivide_56 _),fun _ _ => more (step%L.intDivide_60 _)⟩

private theorem convertInt {v : Value} {pc mid dst : Int64} (site : Conversion.Calls pc mid dst)
    (val : Holds s v) (width : s.get .X8 = 2) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t Conversion.callRegs ∧
      ((v.convert .integer = none ∧ exec (gas+364) pc s = exec g pc%L.overflow t) ∨
       ∃ a : Int16, v.convert .integer = some (.integer a) ∧ Holds t (.integer a) ∧
         exec (gas+364) pc s = exec g dst t) := by
  obtain ⟨g,t,left,run,fr,res⟩ := site.run val (kind := .integer) width gas
  refine ⟨g,t,left,fr,?_⟩
  have shape : v.convert .integer = none ∨ ∃ a : Int16, v.convert .integer = some (.integer a) := by
    cases v <;> simp only [Value.convert] <;> try split
    all_goals first | exact .inl rfl | exact .inr ⟨_,rfl⟩
  rcases shape with eq | ⟨a,eq⟩ <;> rw [Value.coerceTo,eq] at res run
  · exact .inl ⟨eq,run⟩
  · change Conversion.Result t (.ok (.integer a)) at res
    rcases res with h | h
    · contradiction
    cases h with
    | ordinary out _ => exact .inr ⟨a,eq,out,run⟩

private theorem swap (left : Holds s (.integer a)) (right : Waiting s r (operator rem))
    (gas : Nat) :
    ∃ t, exec (gas+10) pc%L.intDivide_16 s = exec gas pc%L.intDivide_56 t ∧
      Frame s t swapRegs ∧ Holds t r ∧ t.get .X5 = CPU.widen (operator rem) ∧
      (t.get .X16).toNat = a.toInt.natAbs ∧ t.get .X3 = signWord (negative a) := by
  execute_pc L.intDivide_16 .. L.intDivide_52
  simp only [get_put,ite_true,reduceCtorEq,ite_false]
  refine ⟨_,rfl,?_,restored ?_ ?_ ?_ ?_,?_,?_,?_⟩
  · keep_registers
  · simp only [get_put,ite_true,reduceCtorEq,ite_false,right.tag]
    exact (unpackTag _ _).2
  · simp [get_put,right.code]
  · intro ne; simp [get_put,right.expo ne]
  · simp [get_put,right.man]
  · simp only [get_put,ite_true,reduceCtorEq,ite_false,right.tag]
    exact (unpackTag _ _).1
  · simp [get_put,left.2.2]
  · simp [get_put,left.1,negative]

private theorem rhs (converted : l.convert .integer = some (.integer a)) (left : Holds s (.integer a))
    (right : Waiting s r (operator rem)) (dest : s.get .X8 = 2) (lo : n+442 ≤ gas) :
    Outcome s (exec gas pc%L.intDivide_16 s) n (Spec.integerDivide rem l r) := by
  obtain ⟨k,rfl⟩ := splitGas gas 10
  obtain ⟨t,run,fr,val,oper,mag,sg⟩ := swap left right k
  obtain ⟨i,rfl⟩ := splitGas k 364
  obtain ⟨g,u,fuel,ft,answer⟩ := convertInt last val ((fr.reg _ (by decide)).trans dest) i
  have keep : Frame s u regs := (fr.weaken (by decide)).trans (ft.weaken (by decide))
  rw [run]
  rcases answer with ⟨bad,step⟩ | ⟨b,ok,out,step⟩
  · rw [step,Spec.integerDivide,converted,bad]
    exact .overflow (g := g) (by omega) keep rfl
  · rw [step,resultOf converted ok]
    have am : (u.get .X16).toNat = a.toInt.natAbs := by rw [ft.reg _ (by decide),mag]
    exact (compute am ((ft.reg _ (by decide)).trans sg) out ((ft.reg _ (by decide)).trans oper)
      (by omega : n+68 ≤ g)).before keep

theorem run (left : Holds s l) (right : Other s r) (op : s.get .X8 = CPU.widen (operator rem))
    (lo : n+808 ≤ gas) : Outcome s (exec gas pc%L.intDivide s) n (Spec.integerDivide rem l r) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  let m := (s.put .X3 (s.get .X3 + (s.get .X8 <<< (1:Nat)))).put .X8 2
  have fr : Frame s m [.X3,.X8] := (Frame.refl.put (by decide)).put (by decide)
  have parked : Waiting m r (operator rem) :=
    ⟨by simp [m,get_put,op,right.sign,tagged],(fr.reg _ (by decide)).trans right.code,
      fun ne => (fr.reg _ (by decide)).trans (right.expo ne),
      by rw [fr.reg _ (by decide),right.man]⟩
  have dst : m.get .X8 = 2 := by simp [m,get_put]
  obtain ⟨i,rfl⟩ := splitGas k 364
  obtain ⟨g,u,fuel,ft,answer⟩ := convertInt first (left.frame fr) dst i
  have keep : Frame s u regs := (fr.weaken (by decide)).trans (ft.weaken (by decide))
  execute_pc L.intDivide .. L.intDivide_4
  rcases answer with ⟨bad,step⟩ | ⟨a,ok,out,step⟩
  · rw [step,Spec.integerDivide,bad]
    exact .overflow (g := g) (by omega) keep rfl
  · rw [step]
    exact (rhs ok out (parked.frame ft) ((ft.reg _ (by decide)).trans dst)
      (by omega : n+442 ≤ g)).before keep

end GWBasic.Proofs.Interactive.Entry.Arithmetic.IntDivision
