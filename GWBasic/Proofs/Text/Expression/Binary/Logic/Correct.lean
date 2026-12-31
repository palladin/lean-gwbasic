import GWBasic.Proofs.Text.Expression.Binary.Logic.Operands
import GWBasic.Proofs.Interactive.Division.RunInteger
import GWBasic.Proofs.Text.Expression.Scanned

namespace GWBasic.Proofs.Text.Expression.Binary

open Core AArch64 Interactive
open Control (Correction)
open Interactive.Entry (Frame get_put splitGas compared compared_eq get_compared)
open Kraken.AArch64 (MachineData MachineState)
open Control.Path renaming more → silent
open Temps (At)
open Spec (Datum Code Value)
open Spec.Expression (Infix)

variable {s t : CPU.State} {m u : MachineState} {d : MachineData} {dst : Int64} {a n i j gas : Nat}
  {b : UInt8} {x y : Value} {op : Infix} {left right : Datum} {w shadow : Spec.Workspace}
  {env : Runtime} {loc : Option Nat} {lines : List Spec.Line} {last : Nat} {st : Stack}
  {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending} {P : Invariant}
  {k : Action.Done Datum}

namespace Logic

open Interactive.Entry.Packed (Holds signWord)
open Interactive.Entry.Scan.Extended.Arithmetic.IntDivision (negative)

variable {l r' : Int16} {isAnd : Bool} {v z : Word}

/-! Choose the instruction from the operator byte, compute the result and restore its sign and magnitude. -/

section
open Machine (reg)

def operation (andOp : Bool) : Infix := if andOp then .andBits else .orBits

verify_text L.logicalRight .. L.logicalRight_4
verify_text L.logicalRight_12 .. L.logicalRight_12

theorem order : combine isAnd (bits r') (bits l) = bits (result isAnd l r') := by
  rw [←combine_eq]
  cases isAnd
  · exact BitVec.or_comm ..
  · exact BitVec.and_comm ..

theorem calculateBoth (h : At n textpc%L.logicalRight s m)
    (left : s.get .X16 = bits l) (right : s.get .X17 = bits r')
    (op : s.get .X5 = CPU.widen (byte (operation isAnd))) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X17] ∧ At n textpc%L.logicalSign t u ∧
      t.get .X17 = bits (result isAnd l r') ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let c := compared s .X5 238
  have path := (silent (gas := 1) (textstep%L.logicalRight s)).trans
    (silent (gas := 0) (textstep%L.logicalRight_4 c))
  obtain ⟨b,hb,kb,x⟩ := h.path path (gas+2)
  have cond : c.equal = isAnd := by simp only [c,compared_eq,op];cases isAnd <;> rfl
  have val : combine isAnd (c.get .X17) (c.get .X16) = bits (result isAnd l r') := by
    simp only [c,get_compared,left,right,order]
  rw [cond] at hb
  cases isAnd with
  | false =>
    rw [ite_eq_left (by decide)] at hb
    obtain ⟨u,last,ku,y⟩ := calculate hb false (gas+1)
    exact ⟨gas+1,_,u,by omega,Frame.refl.cmp.put (by decide),last,
      by rw [get_put,ite_eq_left rfl];exact val,kb.trans ku,x.trans y⟩
  | true =>
    rw [ite_eq_right (by decide)] at hb
    obtain ⟨v,hv,kv,y⟩ := calculate hb true (gas+1)
    obtain ⟨u,last,ku,z⟩ := hv.step (textstep%L.logicalRight_12 _) gas
    exact ⟨gas,_,u,by omega,Frame.refl.cmp.put (by decide),last,
      by rw [get_put,ite_eq_left rfl];exact val,kb.trans (kv.trans ku),(x.trans y).trans z⟩

theorem execute (h : At n textpc%L.logicalOperands s m)
    (mag : (s.get .X16).toNat = l.toInt.natAbs) (sg : s.get .X3 = signWord (negative l))
    (right : Holds s (.integer r')) (op : s.get .X5 = CPU.widen (byte (operation isAnd))) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t (.X16::finalRegs) ∧ At n textpc%L.atomReady t u ∧
      Holds t (.integer (result isAnd l r')) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+16) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨j,c,b,le,fc,hb,left,rhs,kb,x⟩ := operands h mag sg right (gas+12)
  obtain ⟨i,rfl⟩ := splitGas j 4
  obtain ⟨f,d,v,lo,fd,hv,ans,kv,y⟩ := calculateBoth hb left rhs ((fc.reg _ (by decide)).trans op) i
  obtain ⟨k,rfl⟩ := splitGas f 8
  have code := (fd.reg .X15 (by decide)).trans ((fc.reg _ (by decide)).trans right.2.1)
  obtain ⟨g,t,u,low,ft,last,held,ku,z⟩ := finish hv ans code k
  exact ⟨g,t,u,by omega,((fc.weaken (by decide)).trans (fd.weaken (by decide))).trans
    (ft.weaken (by decide)),last,held,kb.trans (kv.trans ku),(x.trans y).trans z⟩

end

/-! Conversion is left to right. In particular a left operand overflow takes precedence over a string on the right. -/

theorem number (x : Value) : (Datum.num x).integer =
    (match x.convert .integer with
     | some (.integer z) => pure z.toInt
     | _ => throw (.basic .overflow) : Spec.Action Int) := by
  rfl

theorem leftString (s : String) (right : Datum) :
    Spec.Expression.apply (operation isAnd) (.str s) right = throw (.basic .typeMismatch) := by
  cases isAnd <;> rfl

theorem leftError (bad : x.convert .integer = none) (right : Datum) :
    Spec.Expression.apply (operation isAnd) (.num x) right = throw (.basic .overflow) := by
  cases isAnd <;> simp only [operation, Bool.false_eq_true, ite_false, ite_true,
    Spec.Expression.apply, number, bad] <;> rfl

theorem rightString (ok : x.convert .integer = some (.integer l)) (s : String) :
    Spec.Expression.apply (operation isAnd) (.num x) (.str s) = throw (.basic .typeMismatch) := by
  cases isAnd <;> simp only [operation, Bool.false_eq_true, ite_false, ite_true,
    Spec.Expression.apply, number, ok] <;> rfl

theorem rightError (ok : x.convert .integer = some (.integer l)) (bad : y.convert .integer = none) :
    Spec.Expression.apply (operation isAnd) (.num x) (.num y) = throw (.basic .overflow) := by
  cases isAnd <;> simp only [operation, Bool.false_eq_true, ite_false, ite_true,
    Spec.Expression.apply, number, ok, bad] <;> rfl

theorem success (ok : x.convert .integer = some (.integer l)) (good : y.convert .integer = some (.integer r')) :
    Spec.Expression.apply (operation isAnd) (.num x) (.num y) =
      pure (.num (.integer (result isAnd l r'))) := by
  cases isAnd <;> simp only [operation, Bool.false_eq_true, ite_false, ite_true,
    Spec.Expression.apply, number, ok, good, result]
  all_goals
    conv => rhs; rw [←integer l,←integer r']
    rfl

/-! A string on the left fails immediately. A string on the right still requires the left integer conversion. -/

section
verify_text L.logical .. L.logical_28

def route (left right : Datum) : Int64 :=
  if isString left then textpc%L.typeMismatch else
  if !isString right then textpc%L.intDivide else textpc%L.logical_16

theorem branch (lhs : Returned s d left) (rhs : Right a n s d right) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.logical s (route left right) t := by
  let c := compared s .X15 1
  let t := compared c .X5 1
  have x : c.equal = isString left := leftTag lhs
  have y : t.equal = isString right := rightTag (s := s) rhs
  have first := (Path.step (textstep%L.logical s)).add (Path.step (textstep%L.logical_4 c))
  rw [x] at first
  rw [route]
  split
  · rename_i string
    rw [ite_eq_left string] at first
    exact ⟨c,Frame.refl.cmp,first.extend (by decide)⟩
  · rename_i num
    rw [ite_eq_right num] at first
    have path := (first.add (Path.step (textstep%L.logical_8 c))).add (Path.step (textstep%L.logical_12 t))
    rw [y] at path
    exact ⟨t,Frame.refl.cmp.cmp,path⟩

open Interactive.Entry.Scan.Extended renaming more → scanStep
theorem site : Interactive.Entry.Scan.Extended.Conversion.Calls
    textpc%L.logical_20 textpc%L.logical_24 textpc%L.logical_28 :=
  ⟨fun _ _ => scanStep (textstep%L.logical_20 _),fun _ _ => scanStep (textstep%L.logical_24 _)⟩

end

/-! With a number and a string, either the numeric conversion overflows or the following branch signals a type mismatch. -/

section
open Interactive.Entry.Scan.Extended renaming more → scanStep
open Interactive.Entry.Scan.Extended.Arithmetic.IntDivision (convertInt)

theorem mixed (repair : Correction P) (isAnd : Bool) (x : Value) (str : String) :
    Operation P textpc%L.logical_16 31874 (operation isAnd) (.num x) (.str str) := by
  intro w shadow env r loc lines last dst st a n xs s m gas pending k h lhs _ _ _ enough _
  obtain ⟨i,rfl⟩ := splitGas gas 366
  obtain ⟨u,hu,ku,same⟩ := h.machine.step (textstep%L.logical_16 s) (i+365)
  have fr : Frame s (s.put .X8 2) [.X8] := Frame.refl.put (by decide)
  have before := h.move fr hu ku
  cases lhs.result with
  | num val =>
    obtain ⟨g,t,le,ft,out⟩ := convertInt site (val.frame fr) (by simp [get_put]) (i+1)
    rw [same]
    unfold budget at enough
    rcases out with ⟨bad,path⟩ | ⟨l,ok,_,path⟩
    · obtain ⟨b,hb,kb,eq⟩ := scanned hu path
      rw [eq,leftError bad]
      exact (before.move ft hb kb).active.fail repair .overflow pending (by omega)
    · obtain ⟨j,rfl⟩ := splitGas g 1
      rw [scanStep (textstep%L.logical_28 _)] at path
      obtain ⟨b,hb,kb,eq⟩ := scanned hu path
      rw [eq,rightString ok]
      exact (before.move ft hb kb).active.fail repair .typeMismatch pending (by omega)

end

/-! Two numeric operands share the integer-division conversion path. Only the final arithmetic depends on the operator tag. -/

section
open Interactive.Entry.Scan.Extended.Arithmetic.IntDivision (convertBoth)

theorem operatorByte (isAnd : Bool) :
    byte (operation isAnd) = 238 ∨ byte (operation isAnd) = 239 := by
  cases isAnd <;> decide

theorem numeric (repair : Correction P) (isAnd : Bool) (x y : Value) :
    Operation P textpc%L.intDivide 31874 (operation isAnd) (.num x) (.num y) := by
  intro w shadow env r loc lines last dst st a n xs s m gas pending k h lhs rhs op _ enough cont
  cases lhs.result with
  | num left =>
    cases rhs with
    | num right =>
      obtain ⟨i,rfl⟩ := splitGas gas 740
      obtain ⟨g,t,le,ft,out⟩ := convertBoth left right op i
      rcases out with ⟨bad,path⟩ | ⟨l,r',ok,good,mag,sg,val,tag,path⟩
      · obtain ⟨u,hu,ku,same⟩ := scanned h.machine path
        have err := (h.move ft hu ku).active.fail repair .overflow pending
          (by unfold budget at enough;omega : 2000000 ≤ g)
        rw [same]
        rcases bad with bad | ⟨l,ok,bad⟩
        · rw [leftError bad];exact err
        · rw [rightError ok bad];exact err
      · obtain ⟨j,rfl⟩ := splitGas g 4
        obtain ⟨f,c,low,fc,step⟩ := Interactive.Entry.Scan.Extended.Arithmetic.IntDivision.logicalPath
          tag (operatorByte isAnd) j
        obtain ⟨z,rfl⟩ := splitGas f 16
        obtain ⟨b,hb,kb,same⟩ := scanned h.machine (path.trans step)
        have am : (c.get .X16).toNat = l.toInt.natAbs := by rw [fc.reg _ (by decide),mag]
        obtain ⟨q,d,u,pay,fd,hu,ans,ku,eq⟩ := execute hb am ((fc.reg _ (by decide)).trans sg)
          (val.frame fc) ((fc.reg _ (by decide)).trans tag) z
        rw [same,eq,success ok good]
        have top := h.move (ft.trans (fc.weaken (by decide))) hb kb
        exact cont (top.move fd hu ku) ⟨.num ans,fun _ => nofun⟩ (by omega)

end

/-! Every typed AND and OR matches the specification, including both possible conversion failures. -/

theorem selected (repair : Correction P) (isAnd : Bool) (left right : Datum) :
    Operation P (route left right) 31874 (operation isAnd) left right := by
  cases left with
  | num x =>
    cases right with
    | num y => exact numeric repair isAnd x y
    | str s => exact mixed repair isAnd x s
  | str str =>
    intro w shadow env r loc lines last dst st a n xs s m gas pending k h _ _ _ _ enough _
    rw [leftString]
    exact h.active.fail repair .typeMismatch pending (by unfold budget at enough;omega)

theorem operator (repair : Correction P) (isAnd : Bool) (left right : Datum) :
    Operation P textpc%L.logical 31878 (operation isAnd) left right := by
  intro w shadow env r loc lines last dst st a n xs s m gas pending k h lhs rhs tag limit enough cont
  obtain ⟨i,rfl⟩ := splitGas gas 4
  obtain ⟨t,fr,path⟩ := branch lhs.result rhs
  obtain ⟨g,u,le,last,kept,eq⟩ := h.machine.walk path i
  rw [eq]
  exact selected repair isAnd left right pending k (h.move fr last kept) (lhs.keep fr kept)
    (rhs.keep fr kept) ((fr.reg _ (by decide)).trans tag) limit (by omega) cont

theorem correct (repair : Correction P) : Logical P := by
  intro op tag left right
  rcases tag with rfl | rfl
  · exact operator repair true left right
  · exact operator repair false left right

end Logic
end GWBasic.Proofs.Text.Expression.Binary
