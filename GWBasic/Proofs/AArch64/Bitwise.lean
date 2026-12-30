import GWBasic.Proofs.AArch64.Instructions

/-! Kraken encodes fixed shifts as bitfield instructions. Characterize
the aliases before using them in the instruction checker. -/

namespace GWBasic.AArch64.CPU

open GWBasic.AArch64.Machine
open Kraken.AArch64 (MachineData MachineState XReg Instr RegWidth StatusFlags evalUBFM evalSBFM)
set_option maxRecDepth 8192

theorem shiftRight (x : Word) (r : Nat) (h : r < 64) :
    evalUBFM (w:=.W64) x r 63 = x >>> r := by
  simp only [evalUBFM,RegWidth.bits, Nat.mod_eq_of_lt h, show 63 % 64 = 63 by decide,
    ite_eq_left (show 63 ≥ r by omega),BitVec.take, BitVec.zeroExtend]
  ext i hi
  simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight]
  intro ht
  change i < 63 - r%64 + 1
  apply Classical.byContradiction
  intro hn
  rw [BitVec.getLsbD_of_ge x _ (by omega : 64 ≤ r+i)] at ht
  contradiction

theorem shiftLeft (x : Word) (r : Nat) (h : r < 64) (nz : 0 < r) :
    evalUBFM (w:=.W64) x r (r-1) = x <<< (64-r) := by
  simp only [evalUBFM,RegWidth.bits, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : r-1 <64),
    ite_eq_right (by omega : ¬ r-1 ≥ r),BitVec.take, BitVec.zeroExtend]
  ext i hi
  simp [BitVec.getElem_setWidth,BitVec.getElem_shiftLeft]
  change i < 64 at hi
  rw [decide_eq_true (by omega : i - (64 - r) < (r - 1) % 64 + 1), Bool.true_and]
  rfl

theorem signedHalf (x : Word) :
    evalSBFM (w:=.W64) x 1 63 = x.sshiftRight 1 := by
  change ((x >>> (1 : Nat)).take 63).signExtend 64 = _
  ext i hi
  rw [BitVec.getElem_signExtend,BitVec.getElem_sshiftRight]
  by_cases h : i < 63
  · rw [dite_eq_left h,dite_eq_left (show 1+i<64 by omega)]
    simp [BitVec.take, BitVec.getLsbD_eq_getElem (show 1+i<64 by omega)]
  · rw [dite_eq_right h,dite_eq_right (show ¬ 1+i<64 by omega)]
    simp [BitVec.take, BitVec.msb]

variable {L : Kraken.Labels} {n i : Nat}

def field (r a : XReg) (low high : Nat) :
    Option (Rule L n i ⟨.W64, .UBFM (reg r) (reg a) low high⟩) :=
  if ok : low < 64 ∧ high = 63 then
    writeReg r (fun get => get a >>> low) (by
      intro d p
      change @Except.ok String MachineState ⟨assign d r
        (evalUBFM (w:=.W64) ((val d a).take 64) low high), p+4⟩ = _
      rw [ok.2,shiftRight _ _ ok.1]
      simp [BitVec.take])
  else if ok : low < 64 ∧ 0 < low ∧ high = low-1 then
    writeReg r (fun get => get a <<< (64-low)) (by
      intro d p
      change @Except.ok String MachineState ⟨assign d r
        (evalUBFM (w:=.W64) ((val d a).take 64) low high), p+4⟩ = _
      rw [ok.2.2,shiftLeft _ _ ok.1 ok.2.1]
      simp [BitVec.take])
  else none

def tested (s : State) (r : XReg) (v : Word) : State :=
  let bits := s.get r &&& v
  {s with equal := bits == 0, ge := false, signedLT := bits.msb}

def testBits (a : XReg) (k : Int64) :
    Option (Rule L n i ⟨.W64, .ANDS_i zr (reg a) (.int64 k)⟩) :=
  if ok : i + 1 < n then
    some ⟨fun s => tested {s with pc := s.pc+4} a (imm k), by
      intro s d hd hs bound hi
      subst i
      let x := s.get a &&& imm k
      let t := {d with status := StatusFlags.from_result x {c := false, v := false}}
      refine ⟨⟨t,s.pc+4⟩, ?_, ⟨rfl,hd.vars,hd.mem,rfl,rfl,?_⟩, ⟨rfl,rfl,fun _ _ _ _ => rfl⟩,
        addressOK.next hs.pc bound ok, hs.lr, hs.link, hs.base, hs.scratch⟩
      · change @Except.ok String MachineState
          ⟨{d with status := StatusFlags.from_result ((val d a).take 64 &&& imm k) {c := false, v := false}}, s.pc+4⟩ = _
        simp [BitVec.take,hd.values,t,x]
      · change (x.msb != false) = x.msb
        cases x.msb <;> rfl
      ⟩
  else none

end GWBasic.AArch64.CPU
