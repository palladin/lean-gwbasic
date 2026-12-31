import GWBasic.Proofs.Text.Expression.Nested
import GWBasic.Proofs.Text.Defaults.Letter

/-! The source identifier and byte loop consume the same uppercase letters, digits and periods. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Tail Tokens)
open Interactive.Entry.Flow (packed head)
open Kraken.AArch64 (MachineData)
open Statement (Fragment)
open Spec (Code Token wordChar)
open Record (unpack)

variable {next : Int64} {d : MachineData} {a i : Nat} {r : Fragment} {xs ys : Code} {c : Char}
  {cs : List Char} {b : UInt8} {letter : Fin 26}

abbrev initial (i : Fin 26) := Defaults.letter i.val
abbrev text (cs : List Char) (xs : Code) := cs.map Token.char ++ xs
abbrev bytes (cs : List Char) := cs.map (·.toNat.toUInt8)
abbrev letterByte (b : UInt8) :=
  Defaults.alpha b ∨ (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ b = 46

theorem packedText (cs : List Char) (xs : Code) :
    packed (text cs xs) = bytes cs ++ packed xs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (List.cons c.toNat.toUInt8) ih

theorem letters (h : Tail r (text cs xs)) (all : ∀ d ∈ cs, wordChar d) :
    Tail r xs ∧ args (text cs xs) = text cs (args xs) ∧ rest (text cs xs) = rest xs ∧
    (∀ d ∈ cs, d.toNat ≤ 126 ∧ letterByte d.toNat.toUInt8) := by
  induction cs with
  | nil => exact ⟨h,rfl,rfl,by simp⟩
  | cons c cs ih =>
    change Tail r (.char c :: text cs xs) at h
    have word := all c (by simp)
    have test : ∀ b : UInt8, wordChar (Char.ofNat b.toNat) →
        (Char.ofNat b.toNat).toNat ≤ 126 ∧ ((Char.ofNat b.toNat).isLower = false → letterByte b) :=
      by decide +kernel
    specialize test c.toNat.toUInt8
    rw [Statement.char_code h.ok] at test
    obtain ⟨small,valid⟩ := test word
    have ch := Defaults.consumed h small (by intro eq;subst c;contradiction)
      (by intro eq;subst c;contradiction) (by intro eq;subst c;contradiction)
    obtain ⟨tail,hi,nxt,chars⟩ := ih ch.tail (fun a ha => all a (by simp [ha]))
    have shape := h.shape
    have one : unpack (.char c :: text cs xs) = .char c :: unpack (text cs xs) := by
      simp [unpack,Record.unpackToken,Record.expandByte,small]
    rw [one] at shape
    refine ⟨tail,ch.high.trans (congrArg (List.cons (.char c)) hi),?_,?_⟩
    · exact ch.next.trans ((sameRest ch.tail.toTokens).trans nxt)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨small,valid (shape.char rfl)⟩
      · exact chars a ha

theorem stop (h : Tokens xs) (sep : Statement.separated (unpack xs)) : ¬ letterByte (head xs) := by
  intro test
  obtain ⟨b,eq⟩ : ∃ b, head xs = b := ⟨_,rfl⟩
  rw [eq] at test
  have all : ∀ b : UInt8, letterByte b → 32 ≤ b.toNat ∧ b.toNat ≤ 126 ∧
      (Char.ofNat b.toNat).toNat ≤ 126 ∧ wordChar (Char.ofNat b.toNat) := by decide +kernel
  obtain ⟨lo,hi,small,ok⟩ := all b test
  obtain ⟨ys,rfl⟩ := Control.Path.symbol h eq lo hi
  have one : unpack (.char (Char.ofNat b.toNat) :: ys) = .char (Char.ofNat b.toNat) :: unpack ys := by
    simp [unpack,Record.unpackToken,Record.expandByte,small]
  rw [Statement.separated,one,List.takeWhile_cons] at sep
  rw [ite_eq_left (show Measure.matchesChar wordChar (.char (Char.ofNat b.toNat)) from ok)] at sep
  contradiction

end GWBasic.Proofs.Text.Expression.Symbols
