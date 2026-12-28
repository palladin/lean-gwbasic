import Reference.AArch64.Layout
import Reference.Language.Syntax

namespace GWBasic.Reference.AArch64

/-- A through Z use consecutive, aligned 64-bit slots below the listing. -/
def envBase : Word := 0x800

def slot (v : Variable) : Word := envBase + BitVec.ofNat 64 (v.val * 8)

theorem slot_nat (v : Variable) : (slot v).toNat = 0x800 + v.val * 8 := by
  rw [slot, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod,
      show envBase.toNat = 0x800 from rfl, Nat.mod_eq_of_lt]
  omega

theorem slot_aligned (v : Variable) : slot v &&& 7 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, slot_nat]
  change (2048 + v.val * 8) &&& (2^3 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Check the whole address, including alignment, before accepting a variable. -/
def variableAt? (addr : Word) : Option Variable :=
  let i := (addr.toNat - envBase.toNat) / 8
  if h : i < 26 then
    let v : Variable := ⟨i, h⟩
    if addr = slot v then some v else none
  else none

@[simp] theorem variableAt?_slot (v : Variable) : variableAt? (slot v) = some v := by
  have idx : ((slot v).toNat - envBase.toNat) / 8 = v.val := by
    rw [slot_nat, show envBase.toNat = 2048 from rfl]
    omega
  simp [variableAt?, idx, v.isLt]

theorem variableAt?_eq_some {w : Word} {v : Variable} (h : variableAt? w = some v) :
    w = slot v := by
  unfold variableAt? at h
  dsimp only at h
  split at h
  · split at h
    · cases h; assumption
    · contradiction
  · contradiction

/-- LET packs the destination into the aligned portion of the opcode word,
leaving the full operand available for signed literals or a source address. -/
inductive Opcode where
  | print
  | goto
  | endProgram
  | printVar
  | assign (dest : Variable)
  | copy (dest : Variable)
  | skip
  | invalid
  deriving Repr, DecidableEq

namespace Opcode

def word : Opcode → Word
  | .print => 1
  | .goto => 2
  | .endProgram => 3
  | .printVar => 4
  | .assign dest => slot dest ||| 5
  | .copy dest => slot dest ||| 6
  | .skip => 7
  | .invalid => 8

theorem assign_tag (v : Variable) : (assign v).word &&& 7 = 5 := by
  rw [word, BitVec.and_or_distrib_right, slot_aligned]
  rfl

theorem copy_tag (v : Variable) : (copy v).word &&& 7 = 6 := by
  rw [word, BitVec.and_or_distrib_right, slot_aligned]
  rfl

private theorem slot_mask (v : Variable) : slot v &&& ~~~7 = slot v := by
  have split := BitVec.and_or_distrib_left (x := slot v) (y := 7) (z := ~~~7)
  rw [BitVec.or_not_self, BitVec.and_allOnes, slot_aligned] at split
  simpa using split.symm

theorem assign_dest (v : Variable) : (assign v).word &&& ~~~7 = slot v := by
  rw [word, BitVec.and_or_distrib_right, slot_mask,
      show (5 : Word) &&& ~~~7 = 0#64 from rfl, BitVec.or_zero]

theorem copy_dest (v : Variable) : (copy v).word &&& ~~~7 = slot v := by
  rw [word, BitVec.and_or_distrib_right, slot_mask,
      show (6 : Word) &&& ~~~7 = 0#64 from rfl, BitVec.or_zero]

def decode? (w : Word) : Option Opcode :=
  let candidates := match variableAt? (w &&& ~~~7) with
    | none => [print, goto, endProgram, printVar, skip, invalid]
    | some dest => [assign dest, copy dest]
  candidates.find? (fun op => w == op.word)

@[simp] theorem decode?_word (op : Opcode) : decode? op.word = some op := by
  cases op with
  | assign dest => rw [decode?, assign_dest, variableAt?_slot]; simp
  | copy dest =>
    have ne : (copy dest).word ≠ (assign dest).word := by
      intro h
      have tag := copy_tag dest
      rw [h, assign_tag] at tag
      contradiction
    rw [decode?, copy_dest, variableAt?_slot]
    simp [ne]
  | print | goto | endProgram | printVar | skip | invalid => rfl

theorem decode?_eq_some_iff {w : Word} {op : Opcode} :
    decode? w = some op ↔ w = op.word := by
  constructor
  · intro h
    unfold decode? at h
    simpa using List.find?_some h
  · rintro rfl
    exact decode?_word op

end Opcode

end GWBasic.Reference.AArch64
