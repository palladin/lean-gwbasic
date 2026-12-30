import GWBasic.Proofs.Interactive.Division.Gate
import GWBasic.Proofs.Interactive.Conversion.Calls
import GWBasic.Proofs.Interactive.Addition.Promote

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic.IntDivision

open GWBasic.Core GWBasic.AArch64
open Spec (Value)
open Spec.MBF
open_packed

variable {s : CPU.State} {gas n : Nat} {l r : Value} {a : Int16} {rem : Bool}

private theorem first : Conversion.Calls pc%L.intDivide_8 pc%L.intDivide_12 pc%L.intDivide_16 :=
  ⟨fun _ _ => more (step%L.intDivide_8 _),fun _ _ => more (step%L.intDivide_12 _)⟩

private theorem last : Conversion.Calls pc%L.intDivide_56 pc%L.intDivide_60 pc%L.intDivide_64 :=
  ⟨fun _ _ => more (step%L.intDivide_56 _),fun _ _ => more (step%L.intDivide_60 _)⟩

theorem convertInt {v : Value} {pc mid dst : Int64} (site : Conversion.Calls pc mid dst)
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

private theorem swap {code : UInt8} (left : Holds s (.integer a)) (right : Waiting s r code)
    (gas : Nat) :
    ∃ t, exec (gas+10) pc%L.intDivide_16 s = exec gas pc%L.intDivide_56 t ∧
      Frame s t swapRegs ∧ Holds t r ∧ t.get .X5 = CPU.widen code ∧
      (t.get .X16).toNat = a.toInt.natAbs ∧ t.get .X3 = signWord (negative a) := by
  scan_pc L.intDivide_16 .. L.intDivide_52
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

/-- On success X16 and X3 contain the first integer and X17 and X23
contain the second. Both signs are explicit. The first failing conversion
stops execution before any further operand is examined. -/
theorem convertBoth {code : UInt8} (left : Holds s l) (right : Other s r)
    (op : s.get .X8 = CPU.widen code) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t regs ∧
      (((l.convert .integer = none ∨
          ∃ a : Int16, l.convert .integer = some (.integer a) ∧ r.convert .integer = none) ∧
        exec (gas+740) pc%L.intDivide s = exec g pc%L.overflow t) ∨
       ∃ a b : Int16, l.convert .integer = some (.integer a) ∧
         r.convert .integer = some (.integer b) ∧
         (t.get .X16).toNat = a.toInt.natAbs ∧ t.get .X3 = signWord (negative a) ∧
         Holds t (.integer b) ∧ t.get .X5 = CPU.widen code ∧
         exec (gas+740) pc%L.intDivide s = exec g pc%L.intDivide_64 t) := by
  let m := (s.put .X3 (s.get .X3 + (s.get .X8 <<< (1:Nat)))).put .X8 2
  have fr : Frame s m [.X3,.X8] := (Frame.refl.put (by decide)).put (by decide)
  have parked : Waiting m r code :=
    ⟨by simp [m,get_put,op,right.sign,tagged],(fr.reg _ (by decide)).trans right.code,
      fun ne => (fr.reg _ (by decide)).trans (right.expo ne),
      by rw [fr.reg _ (by decide),right.man]⟩
  have dst : m.get .X8 = 2 := by simp [m,get_put]
  obtain ⟨g,u,fuel,ft,answer⟩ := convertInt first (left.frame fr) dst (gas+374)
  have keep : Frame s u regs := (fr.weaken (by decide)).trans (ft.weaken (by decide))
  scan_pc L.intDivide .. L.intDivide_4
  rcases answer with ⟨bad,step⟩ | ⟨a,ok,out,step⟩
  · exact ⟨g,u,by omega,keep,.inl ⟨.inl bad,step⟩⟩
  obtain ⟨k,rfl⟩ := splitGas g 10
  obtain ⟨v,run,fv,val,oper,mag,sg⟩ := swap out (parked.frame ft) k
  obtain ⟨i,rfl⟩ := splitGas k 364
  obtain ⟨j,t,le,fx,result⟩ := convertInt last val
    ((fv.reg _ (by decide)).trans ((ft.reg _ (by decide)).trans dst)) i
  have all := (keep.trans (fv.weaken (by decide))).trans (fx.weaken (by decide))
  refine ⟨j,t,by omega,all,?_⟩
  rw [step,run]
  rcases result with ⟨bad,endAt⟩ | ⟨b,good,held,endAt⟩
  · exact .inl ⟨.inr ⟨a,ok,bad⟩,endAt⟩
  · exact .inr ⟨a,b,ok,good,by rw [fx.reg _ (by decide),mag],
      (fx.reg _ (by decide)).trans sg,held,(fx.reg _ (by decide)).trans oper,endAt⟩

theorem run (left : Holds s l) (right : Other s r) (op : s.get .X8 = CPU.widen (operator rem))
    (lo : n+812 ≤ gas) : Outcome s (exec gas pc%L.intDivide s) n (Spec.integerDivide rem l r) := by
  obtain ⟨k,rfl⟩ := splitGas gas 740
  obtain ⟨g,u,fuel,fr,answer⟩ := convertBoth left right op k
  rcases answer with ⟨bad,step⟩ | ⟨a,b,ok,good,mag,sg,val,oper,step⟩
  · rw [step,Spec.integerDivide]
    rcases bad with bad | ⟨a,ok,bad⟩
    · rw [bad];exact .overflow (g := g) (by omega) fr rfl
    · rw [ok,bad];exact .overflow (g := g) (by omega) fr rfl
  · obtain ⟨i,rfl⟩ := splitGas g 4
    obtain ⟨j,t,le,ft,path⟩ := dividePath oper i
    rw [step,path,resultOf ok good]
    have am : (t.get .X16).toNat = a.toInt.natAbs := by rw [ft.reg _ (by decide),mag]
    exact (compute am ((ft.reg _ (by decide)).trans sg) (val.frame ft)
      ((ft.reg _ (by decide)).trans oper) (by omega : n+68 ≤ j)).before (fr.trans (ft.weaken (by decide)))

end Arithmetic.IntDivision
end_images

end GWBasic.Proofs.Interactive.Entry
