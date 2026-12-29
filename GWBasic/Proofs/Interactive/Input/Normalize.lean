import GWBasic.Proofs.Interactive.LiteralText

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Reader (chars)

/-- X6 records whether a decimal point or a type suffix has already
been seen. A comma starts a fresh numeric field. -/
inductive Mode where
  | start | point | done
  deriving DecidableEq

def modeByte : Mode → Word
  | .start => 0
  | .point => 1
  | .done => 2

inductive Action where
  | skip | reject | copy | comma | suffix | point
  deriving DecidableEq

def action (q : Mode) (b : UInt8) : Action :=
  if b = 44 then .comma
  else if q = .done ∨ b = 32 then .skip
  else if b = 37 then .reject
  else if b = 35 ∨ b = 33 then .suffix
  else if b ≠ 46 then .copy
  else if q = .point then .skip else .point

def normalized (q : Mode) : List UInt8 → Option (List UInt8)
  | [] => some []
  | b :: xs =>
    match action q b with
    | .skip => normalized q xs
    | .reject => none
    | .copy => (normalized q xs).map (b :: ·)
    | .comma => (normalized .start xs).map (b :: ·)
    | .suffix => (normalized .done xs).map (b :: ·)
    | .point => (normalized .point xs).map (b :: ·)

private theorem byteEq (b v : UInt8) : Char.ofNat b.toNat = Char.ofNat v.toNat ↔ b = v := by
  rw [← beq_iff_eq,Scan.char_is,beq_iff_eq]

private theorem agrees (p d : Bool) (xs : List UInt8) :
    Spec.normalize.loop p d (chars xs) =
      (normalized (if d then .done else if p then .point else .start) xs).map chars := by
  induction xs generalizing p d with
  | nil => rfl
  | cons b xs ih =>
    have more (v : UInt8) (vs : List UInt8) : chars (v :: vs) = Char.ofNat v.toNat :: chars vs := rfl
    have comma : Char.ofNat b.toNat = ',' ↔ b = 44 := byteEq b 44
    have space : Char.ofNat b.toNat = ' ' ↔ b = 32 := byteEq b 32
    have percent : Char.ofNat b.toNat = '%' ↔ b = 37 := byteEq b 37
    have single : Char.ofNat b.toNat = '!' ↔ b = 33 := byteEq b 33
    have dbl : Char.ofNat b.toNat = '#' ↔ b = 35 := byteEq b 35
    have dot : Char.ofNat b.toNat = '.' ↔ b = 46 := byteEq b 46
    rw [normalized,show chars (b::xs) = Char.ofNat b.toNat :: chars xs from rfl]
    by_cases c : b = 44
    · subst b
      rw [show Char.ofNat (44 : UInt8).toNat = ',' from rfl,Spec.normalize.loop,ih]
      simp [action,chars,Function.comp_def]
    rw [Spec.normalize.loop]
    all_goals try exact mt comma.mp c
    by_cases sp : b = 32
    · subst b
      cases d <;> cases p <;> simp [action,ih]
    by_cases invalid : b = 37
    · subst b
      cases d <;> cases p <;> simp [action,ih]
    by_cases f : b = 35
    · subst b
      cases d <;> cases p <;> simp [action,ih,Function.comp_def,more]
    by_cases g : b = 33
    · subst b
      cases d <;> cases p <;> simp [action,ih,Function.comp_def,more]
    by_cases point : b = 46
    · subst b
      cases d <;> cases p <;> simp [action,ih,Function.comp_def,more]
    have a := mt space.mp sp
    have e := mt percent.mp invalid
    have k := beq_eq_false_iff_ne.mpr (mt single.mp g)
    have l := beq_eq_false_iff_ne.mpr (mt dbl.mp f)
    have r := mt dot.mp point
    cases d <;> cases p <;>
      simp [action,c,sp,invalid,f,g,point,a,e,k,l,r,ih,Function.comp_def,more]

theorem normalized_spec (xs : List UInt8) :
    Spec.normalize (chars xs) = (normalized .start xs).map chars :=
  agrees false false xs

end GWBasic.Proofs.Interactive.Entry.Flow.Input
