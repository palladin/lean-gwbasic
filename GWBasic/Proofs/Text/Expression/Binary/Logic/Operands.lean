import GWBasic.Proofs.Text.Expression.Binary.Types

namespace GWBasic.Proofs.Text.Expression.Binary

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At)
open Spec (Datum Value)

variable {s t : CPU.State} {m u : MachineState} {d : MachineData} {pc dst : Int64}
  {a n i j gas : Nat} {b : UInt8} {x y : Value} {left right : Datum} {last : Nat}
  {r : Statement.Fragment} {k : Action.Done Datum}

namespace Logic

open Interactive.Entry.Packed (Holds signWord)
open Interactive.Entry.Scan.Extended.Arithmetic.IntDivision (negative)

variable {l r' : Int16} {isAnd : Bool} {v z : Word}

/-! The signed 16-bit operands are sign-extended in registers. AND and OR commute with this extension. -/

def bits (l : Int16) : Word := .ofInt 64 l.toInt

def result (isAnd : Bool) (x y : Int16) : Int16 :=
  (if isAnd then x.toUInt16 &&& y.toUInt16 else x.toUInt16 ||| y.toUInt16).toInt16

def combine (isAnd : Bool) (x y : Word) : Word :=
  if isAnd then x &&& y else x ||| y

theorem extended (l : Int16) : bits l = l.toBitVec.signExtend 64 := rfl

theorem combine_eq : combine isAnd (bits l) (bits r') = bits (result isAnd l r') := by
  rw [extended,extended,extended]
  cases isAnd
  · exact BitVec.signExtend_or.symm
  · exact BitVec.signExtend_and.symm

theorem integer (l : Int16) : l.toInt.toInt16 = l := by
  simp

theorem sign (l : Int16) : negative l = true ↔ l.toInt < 0 := by
  simp [negative,Value.negative,Int16.lt_iff_toInt_lt]

theorem signed (mag : v.toNat = l.toInt.natAbs) (sg : z = signWord (negative l)) :
    (if z == 0 then v else 0-v) = bits l := by
  have eq : v = BitVec.ofNat 64 l.toInt.natAbs := by rw [←mag,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [sg,eq,signWord,bits]
  by_cases neg : negative l = true
  · have lt := (sign l).mp neg
    rw [ite_eq_left neg,ite_eq_right (by decide),show l.toInt = -(l.toInt.natAbs : Int) by omega]
    simp [BitVec.ofInt_neg]
  · have le := mt (sign l).mpr neg
    rw [ite_eq_right neg,ite_eq_left (by decide),show l.toInt = (l.toInt.natAbs : Int) by omega]
    simp

/-! Recover the sign and magnitude representation at logicalSign, including the endpoint −32768. -/

theorem signedBounds (l : Int16) :
    (bits l < 32768 ∧ (bits l).toNat = l.toInt.natAbs ∧ negative l = false) ∨
    (32768 ≤ bits l ∧ (0-bits l).toNat = l.toInt.natAbs ∧ negative l = true) := by
  have hi := l.toInt_lt
  have lo : -32768 ≤ l.toInt := l.le_toInt
  by_cases neg : l.toInt < 0
  · right
    have mag : l.toInt.natAbs ≤ 32768 := by omega
    have eq : bits l = 0 - BitVec.ofNat 64 l.toInt.natAbs := by
      unfold bits
      conv => lhs;rw [show l.toInt = -(l.toInt.natAbs : Int) by omega]
      simp [BitVec.ofInt_neg]
    refine ⟨?_,?_,(sign _).mpr neg⟩
    · rw [eq,BitVec.le_def,BitVec.toNat_sub,BitVec.toNat_ofNat]
      change 32768 ≤ (2^64- (l.toInt.natAbs % 2^64) + 0) % 2^64
      omega
    · rw [eq];simp;omega
  · left
    have eq : bits l = BitVec.ofNat 64 l.toInt.natAbs := by
      unfold bits
      conv => lhs;rw [show l.toInt = (l.toInt.natAbs : Int) by omega]
      simp
    rw [eq,BitVec.lt_def,BitVec.toNat_ofNat]
    have sg := mt (sign l).mp neg
    exact ⟨by change _ < 32768;omega,by omega,Bool.eq_false_iff.mpr sg⟩

/-! The signed negation, AND and OR instructions are checked directly against Kraken's register semantics. -/

section
open Machine (reg zr)
open ImageIndex (opcode codeSize)

def negation (r : XReg) : Kraken.AArch64.Instr := ⟨.W64,.SUB_s (reg r) zr ⟨reg r,0,.LSL⟩⟩

theorem negate (h : At n pc s m) (r : XReg) (gas : Nat) (ins : opcode pc = negation r := by rfl)
    (ok : AArch64.ordinary r := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put r (0 - s.get r)) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  apply h.assign _ gas ok bound valid (by rw [ins];exact nofun)
  rw [ins]
  change @Except.ok String MachineState ⟨CPU.assign m.data r
    (0 - ((CPU.val m.data r).take 64 <<< (0 : Nat))),pc+4⟩ = _
  have values : CPU.val m.data r = s.get r := h.rep.state.data.vars r
  simp [BitVec.take,values]

def instruction (isAnd : Bool) : Kraken.AArch64.Instr :=
  if isAnd then ⟨.W64,.AND_s (reg .X17) (reg .X17) ⟨reg .X16,0,.LSL⟩⟩
  else ⟨.W64,.ORR_s (reg .X17) (reg .X17) ⟨reg .X16,0,.LSL⟩⟩

theorem calculate (h : At n pc s m) (isAnd : Bool) (gas : Nat)
    (ins : opcode pc = instruction isAnd := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put .X17 (combine isAnd (s.get .X17) (s.get .X16))) u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  apply h.assign _ gas (by decide) bound valid (by rw [ins];cases isAnd <;> exact nofun)
  rw [ins]
  have values : CPU.val m.data = s.get := (h.rep.state.data.pc s.pc).values
  cases isAnd
  · change @Except.ok String MachineState ⟨CPU.assign m.data .X17
      ((CPU.val m.data .X17).take 64 ||| ((CPU.val m.data .X16).take 64 <<< (0 : Nat))),pc+4⟩ = _
    simp [BitVec.take,values,combine]
  · change @Except.ok String MachineState ⟨CPU.assign m.data .X17
      ((CPU.val m.data .X17).take 64 &&& ((CPU.val m.data .X16).take 64 <<< (0 : Nat))),pc+4⟩ = _
    simp [BitVec.take,values,combine]

end

/-! A nonnegative result is already a magnitude. Negative results require a negation and the sign bit. -/

section
open Machine (reg)

verify_text L.logicalSign .. L.logicalSign_16
verify_text L.logicalSign_24 .. L.logicalSign_28

abbrev finalRegs : List XReg := [.X0,.X14,.X17,.X23]

theorem test (s : CPU.State) :
    ∃ t, Frame s t [.X0,.X14,.X23] ∧ t.get .X23 = 0 ∧
      exec 5 textpc%L.logicalSign s = exec 0
        (if s.get .X17 < 32768 then textpc%L.atomReady else textpc%L.logicalSign_20) t := by
  rw [silent (textstep%L.logicalSign _),
    silent (textstep%L.logicalSign_4 _),
    silent (textstep%L.logicalSign_8 _),
    silent (textstep%L.logicalSign_12 _),
    silent (textstep%L.logicalSign_16 _)]
  simp only [get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    compared_ge,Bool.not_eq_true',decide_eq_false_iff_not,BitVec.not_le]
  refine ⟨_,?_,?_,rfl⟩
  · keep_registers
  · simp [get_put,get_compared]

theorem finish (h : At n textpc%L.logicalSign s m) (val : s.get .X17 = bits l)
    (code : s.get .X15 = 2) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t finalRegs ∧ At n textpc%L.atomReady t u ∧
      Holds t (.integer l) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+8) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨c,fr,zero,path⟩ := test s
  rw [val] at path
  have mag := (fr.reg .X17 (by decide)).trans val
  have len := (fr.reg .X15 (by decide)).trans code
  rcases signedBounds l with ⟨small,abs,sg⟩ | ⟨big,abs,sg⟩
  · rw [ite_eq_left small] at path
    obtain ⟨u,last,k,eq⟩ := h.path path (gas+3)
    refine ⟨gas+3,c,u,by omega,fr.weaken (by decide),last,⟨?_,len,by rw [mag];exact abs⟩,k,eq⟩
    change c.get .X23 = signWord (negative l)
    rw [sg];exact zero
  · rw [ite_eq_right (BitVec.not_lt.mpr big)] at path
    obtain ⟨b,hb,kb,x⟩ := h.path path (gas+3)
    obtain ⟨v,hv,kv,y⟩ := negate hb .X17 (gas+2)
    let d := c.put .X17 (0 - c.get .X17)
    let t := d.put .X23 1
    have run := (silent (gas := 1) (textstep%L.logicalSign_24 d)).trans
      (silent (gas := 0) (textstep%L.logicalSign_28 t))
    obtain ⟨u,last,ku,z⟩ := hv.path run gas
    have ft : Frame s t finalRegs := ((fr.weaken (by decide)).put (by decide)).put (by decide)
    refine ⟨gas,t,u,by omega,ft,last,⟨?_,(ft.reg _ (by decide)).trans code,?_⟩,
      kb.trans (kv.trans ku),(x.trans y).trans z⟩
    · change t.get .X23 = signWord (negative l)
      simp [t,get_put,sg,signWord]
    · simp only [t,d,get_put,ite_true,reduceCtorEq,ite_false,mag];exact abs

end

/-! Convert a magnitude and a sign flag into a signed register, without touching unrelated registers. -/

open Machine (reg)
open ImageIndex (opcode codeSize)

theorem signedOperand (h : At n pc s m) (name : String) (dst : Int64) (r sign : XReg)
    (mag : (s.get r).toNat = l.toInt.natAbs) (sg : s.get sign = signWord (negative l)) (gas : Nat)
    (test : opcode pc = Control.ZeroBranch.instruction false sign name := by rfl)
    (lab : (name,dst) ∈ ImageIndex.labels := by decide +kernel)
    (ins : opcode (pc+4) = negation r := by rfl)
    (ok : AArch64.ordinary r := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (next : index (pc+4) < codeSize := by decide +kernel)
    (hit : addressOK codeSize dst := by decide +kernel)
    (miss : addressOK codeSize (pc+4) := by decide +kernel)
    (skip : pc+4+4 = dst := by rfl) :
    ∃ g t u, gas ≤ g ∧ Frame s t [r] ∧ At n dst t u ∧ t.get r = bits l ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,hb,kb,x⟩ := h.branch false sign name dst (gas+1) test lab bound hit miss
  have eq := signed mag sg
  change (if Control.ZeroBranch.take false (s.get sign) then s.get r else 0-s.get r) = bits l at eq
  by_cases zero : Control.ZeroBranch.take false (s.get sign) = true
  · rw [ite_eq_left zero] at hb eq
    exact ⟨gas+1,s,b,by omega,.refl,hb,eq,kb,x⟩
  rw [ite_eq_right zero] at hb eq
  obtain ⟨u,last,ku,y⟩ := negate hb r gas ins ok next (by rw [skip];exact hit)
  rw [skip] at last
  exact ⟨gas,_,u,by omega,Frame.refl.put (by simp),last,by rw [get_put,ite_eq_left rfl];exact eq,
    kb.trans ku,x.trans y⟩

theorem operands (h : At n textpc%L.logicalOperands s m)
    (mag : (s.get .X16).toNat = l.toInt.natAbs) (sg : s.get .X3 = signWord (negative l))
    (right : Holds s (.integer r')) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X16,.X17] ∧ At n textpc%L.logicalRight t u ∧
      t.get .X16 = bits l ∧ t.get .X17 = bits r' ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨j,c,b,le,fc,hb,left,kb,x⟩ :=
    signedOperand h "logicalLeft" textpc%L.logicalLeft .X16 .X3 mag sg (gas+2)
  obtain ⟨i,rfl⟩ := splitGas j 2
  obtain ⟨g,t,u,lo,ft,last,ans,ku,y⟩ :=
    signedOperand (l := r') hb "logicalRight" textpc%L.logicalRight .X17 .X23
      (by rw [fc.reg _ (by decide)];exact right.2.2)
      ((fc.reg _ (by decide)).trans right.1) i
  exact ⟨g,t,u,by omega,(fc.weaken (by decide)).trans (ft.weaken (by decide)),last,
    (ft.reg _ (by decide)).trans left,ans,kb.trans ku,x.trans y⟩

end Logic
end GWBasic.Proofs.Text.Expression.Binary
