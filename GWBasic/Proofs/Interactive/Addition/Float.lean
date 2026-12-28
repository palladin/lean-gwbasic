import GWBasic.Proofs.Interactive.Addition.Promote
import GWBasic.Proofs.Interactive.Multiplication.Run

/-! Floating-point operations share the widening and magnitude code, with subtraction reversing the second sign. -/

namespace GWBasic.Proofs.Interactive.Entry.Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (BinaryOp NumericType Value)
open Spec.MBF Spec.MBF.Add Packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

variable {l r : Value} {op : BinaryOp}

verify_pc L.sumFloat .. L.sumFloat_24
verify_pc L.sumPromote_60 .. L.sumSign_12

private theorem flip (opCode : s.get .X5 = opWord op) (sgr : s.get .X23 = signWord neg)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4) pc%L.sumSign s = exec g pc%L.sumOrder t ∧
      Frame s t [.X0,.X23] ∧ t.get .X23 = signWord (if op == .minus then !neg else neg) := by
  execute_pc L.sumSign .. L.sumSign_4
  cases op with
  | plus | times =>
    rw [ite_eq_left (by simp [compared_eq,opCode,isMinus])]
    exact ⟨_,_,by omega,rfl,Frame.refl.cmp,sgr⟩
  | minus =>
    rw [ite_eq_right (by simp [compared_eq,opCode,isMinus])]
    execute_pc L.sumSign_8 .. L.sumSign_12
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    · simp [get_put,get_compared,sgr]; exact notSign neg

private theorem both (left : Holds s l) (right : Waiting s r op)
    (target : s.get .X8 = width (dest p)) (a : Fits p l) (b : Fits p r)
    (lo : n+1744 ≤ gas) :
    Done s (exec gas pc%L.sumPromote s) n (floating op p l r) := by
  obtain ⟨j,rfl⟩ := splitGas gas 352
  obtain ⟨g,u,fuel,run,fr,out,kind⟩ := promoteCall left target a pc%L.sumPromote_4 j
  obtain ⟨num,ok⟩ := number out kind
  obtain ⟨k,rfl⟩ := splitGas g 13
  obtain ⟨t,load,ft,val,oper,save⟩ := loadRight num out.1 (right.frame fr) k
  obtain ⟨i,rfl⟩ := splitGas k 352
  obtain ⟨g,w,fuel',run',fw,out',kind'⟩ := promoteCall val
    ((ft.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans target)) b pc%L.sumPromote_60 i
  obtain ⟨num',ok'⟩ := number out' kind'
  rw [more (step%L.sumPromote _)]
  change Done s (exec (j+351) pc%L.convert (s.put .X30 (Int64.toUInt64 pc%L.sumPromote_4).toBitVec)) _ _
  rw [run,load,more (step%L.sumPromote_56 _)]
  change Done s (exec (i+351) pc%L.convert (t.put .X30 (Int64.toUInt64 pc%L.sumPromote_60).toBitVec)) _ _
  rw [run']
  obtain ⟨k,rfl⟩ := splitGas g 2
  have tag := (fw.reg _ (by decide)).trans oper
  let c := compared w .X5 42
  have preserved : Frame t c convRegs := fw.cmp
  have lhs : Second c (magnitude (promote p l)) (promote p l).negative :=
    ⟨(preserved.reg _ (by decide)).trans save.sign,(preserved.reg _ (by decide)).trans save.expo,
      by rw [preserved.reg _ (by decide),save.man]⟩
  have frame : Frame s c regs := (fr.weaken (by decide)).trans
    ((ft.weaken (by decide)).trans (preserved.weaken (by decide)))
  have cmp : Frame w c [] := Frame.refl.cmp
  execute_pc L.sumPromote_60 .. L.sumPromote_64
  unfold floating
  dsimp only
  by_cases mul : op = .times
  · rw [ite_eq_left (by simp [compared_eq,tag,isTimes,mul]),ite_eq_left mul]
    exact (Multiply.run (n := n) (gas := k) lhs (num'.frame cmp) out'.1 ok ok' (by omega)).before frame
  rw [ite_eq_right (by simp [compared_eq,tag,isTimes,mul]),ite_eq_right mul]
  obtain ⟨z,rfl⟩ := splitGas k 4
  obtain ⟨g,y,enough,final,fy,sg⟩ := flip (s := c) tag out'.1 z
  have saved : Second y (magnitude (promote p l)) (promote p l).negative :=
    ⟨(fy.reg _ (by decide)).trans lhs.sign,(fy.reg _ (by decide)).trans lhs.expo,
      by rw [fy.reg _ (by decide),lhs.man]⟩
  change Done s (exec (z+4) pc%L.sumSign c) n _
  rw [final]
  exact ((orderRun (gas := g) (n := n) saved ((num'.frame cmp).frame fy) sg ok ok'
    (by omega)).before fy).before frame

private theorem double (kind : NumericType) : width kind = 8#64 ↔ kind = .double := by
  cases kind <;> decide

private theorem choose (left : Holds s l) (right : Other s r) (oper : s.get .X8 = opWord op)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+7) pc%L.sumFloat s = exec g pc%L.sumPromote t ∧
      Frame s t [.X3,.X8] ∧ Waiting t r op ∧ t.get .X8 = width (dest (precision l.kind r.kind)) := by
  have next {g t} (lo : gas ≤ g) (fr : Frame s t [.X3,.X8])
      (val : t.get .X3 = tagged op r.negative)
      (code : t.get .X8 = width (dest (precision l.kind r.kind))) :
      ∃ g' t', gas ≤ g' ∧ exec g pc%L.sumPromote t = exec g' pc%L.sumPromote t' ∧
        Frame s t' [.X3,.X8] ∧ Waiting t' r op ∧ t'.get .X8 = width (dest (precision l.kind r.kind)) :=
    ⟨g,t,lo,rfl,fr,⟨val,(fr.reg _ (by decide)).trans right.code,
      fun ne => (fr.reg _ (by decide)).trans (right.expo ne),
      by rw [fr.reg _ (by decide),right.man]⟩,code⟩
  execute_pc L.sumFloat .. L.sumFloat_12
  by_cases wide : l.kind = .double
  · rw [ite_eq_left (by simp [compared_eq,get_put,left.width_eq,double,wide])]
    refine next (by omega) ?_ ?_ ?_
    · keep_registers
    · simp [get_put,get_compared,oper,right.sign,tagged]
    · simp [get_put,get_compared,precision,wide]; rfl
  rw [ite_eq_right (by simp [compared_eq,get_put,left.width_eq,double,wide])]
  execute_pc L.sumFloat_16 .. L.sumFloat_20
  by_cases other : r.kind = .double
  · rw [ite_eq_left (by simp [compared_eq,get_put,get_compared,right.code,double,other])]
    refine next (by omega) ?_ ?_ ?_
    · keep_registers
    · simp [get_put,get_compared,oper,right.sign,tagged]
    · simp [get_put,get_compared,precision,other]; rfl
  rw [ite_eq_right (by simp [compared_eq,get_put,get_compared,right.code,double,other]),
    more (step%L.sumFloat_24 _)]
  refine next (by omega) ?_ ?_ ?_
  · keep_registers
  · simp [get_put,get_compared,oper,right.sign,tagged]
  · simp [get_put,precision,wide,other]; rfl

theorem floatRun (left : Holds s l) (right : Other s r) (oper : s.get .X8 = opWord op)
    (lo : n+1751 ≤ gas) :
    Done s (exec gas pc%L.sumFloat s) n (floating op (precision l.kind r.kind) l r) := by
  obtain ⟨k,rfl⟩ := splitGas gas 7
  obtain ⟨g,t,fuel,run,fr,val,target⟩ := choose left right oper k
  rw [run]
  refine (both (gas := g) (n := n) (left.frame fr) val target ?_ ?_ (by omega)).before fr
  · intro h; simp [precision,h]
  · intro h; simp [precision,h]

end GWBasic.Proofs.Interactive.Entry.Arithmetic
