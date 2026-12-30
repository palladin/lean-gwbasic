import GWBasic.Proofs.Text.Defaults.Apply
import GWBasic.Proofs.Text.Expression.Punctuation
import GWBasic.Proofs.Text.Listing.Read

/-! Relate the first source letter to the unsigned range test in DEFDBL.
In particular, LEN is reserved even though its spelling starts with L. -/

namespace GWBasic.Proofs.Text.Defaults

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Screen (Aligned Edge)
open Spec.Session (typeLetter typeRange)
open Interactive.Entry.Flow (split_cons head_cons)

variable {i j need n : Nat} {b : UInt8} {c : Char}

abbrev alpha (b : UInt8) := 65 ≤ b.toNat ∧ b.toNat ≤ 90

abbrev args (xs : Code) := (splitArgs (unpack xs)).1
abbrev rest (xs : Code) := (splitArgs (unpack xs)).2

theorem badName {ts : Code} (h : Spec.textKeywords.contains (Spec.identifier ts).1) :
    typeLetter ts = none := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    cases t with
    | char d => rw [typeLetter];simp only [h,Bool.not_true,Bool.and_false];rfl
    | _ => rfl

theorem badLetter (tail : Tail r xs) (align : Aligned xs) (bad : ¬ alpha (head xs)) :
    typeLetter (args xs) = none := by
  cases xs with
  | nil => rfl
  | cons t xs =>
    cases t with
    | char c =>
      by_cases small : c.toNat ≤ 126
      · have plain : unpack (.char c :: xs) = .char c :: unpack xs := by
          simp [unpack,Record.unpackToken,Record.expandByte,small]
        have shape := tail.shape
        rw [plain] at shape
        have upper := shape.char rfl
        have no : c.isAlpha = false := by
          have all : ∀ b : UInt8, (Char.ofNat b.toNat).isLower = false →
              ¬alpha b → (Char.ofNat b.toNat).isAlpha = false := by decide +kernel
          specialize all c.toNat.toUInt8
          rw [Statement.char_code tail.ok] at all
          rw [head_cons] at bad
          exact all upper bad
        rw [args,plain,splitArgs,Spec.Parser.splitStatement.split]
        dsimp only
        split
        · rfl
        · split
          · rfl
          · rw [typeLetter];simp only [no,Bool.false_and];rfl
      · obtain ⟨eq,h⟩ := Expression.marker_name tail.toTokens align (by omega)
        apply badName
        change Spec.textKeywords.contains (Screen.named _).1
        rw [eq]
        exact h
    | _ => rfl

structure Consumed (r : Fragment) (c : Char) (xs ys : Code) : Prop where
  start : xs = .char c :: ys
  tail : Tail r ys
  high : args xs = .char c :: args ys
  next : rest xs = rest (spaces ys)

theorem consumed (a : Tail r (.char c :: ys)) (small : c.toNat ≤ 126)
    (col : c ≠ ':') (com : c ≠ '\'') (qt : c ≠ '"') : Consumed r c (.char c :: ys) ys := by
  have one : unpack (.char c :: ys) = .char c :: unpack ys := by
    simp [unpack,Record.unpackToken,Record.expandByte,small]
  have shape := a.shape
  rw [one] at shape
  have h := shape.step
  simp [Interactive.Entry.Flow.Lexical.stepMode,qt,com] at h
  have split := split_cons (x := .char c) (unpack ys) (by simpa) (by simpa) (by simpa)
  exact ⟨rfl,a.drop h,by rw [args,one,split],
    by rw [rest,one,split,rest,←a.toTokens.tail.source,split_spaces]⟩

theorem goodLetter (tail : Tail r xs) (align : Aligned xs) (yes : alpha (head xs)) :
    ∃ ys i, i < 26 ∧ (head xs).toNat = 65+i ∧ Consumed r (letter i) xs ys ∧
      Edge (spaces ys) ∧ typeLetter (args xs) = some (letter i,args (spaces ys)) := by
  let i := (head xs).toNat - 65
  unfold alpha at yes
  have hi : i < 26 := by unfold i;omega
  have byte : (head xs).toNat = 65+i := by unfold i;omega
  obtain ⟨ys,e⟩ := Control.Path.symbol tail.toTokens (b := head xs) rfl (by omega) (by omega)
  rw [byte] at e
  change xs = .char (letter i) :: ys at e
  refine ⟨ys,i,hi,byte,?_⟩
  generalize i = j at e hi ⊢
  subst xs
  have all : ∀ j : Fin 26, (letter j.val).isAlpha ∧ (letter j.val) ≠ ':' ∧
      (letter j.val) ≠ '\'' ∧ (letter j.val) ≠ '"' := by decide +kernel
  obtain ⟨isA,col,com,qt⟩ := all ⟨j,hi⟩
  have small : (letter j).toNat ≤ 126 := by rw [code hi];omega
  have eaten := consumed tail small col com qt
  have no := Expression.ordinary align small
  change ¬Spec.textKeywords.contains (Spec.identifier (args _)).1 = true at no
  refine ⟨eaten,align.letter isA small,?_⟩
  rw [eaten.high] at no ⊢
  have next : args (spaces ys) = spaces (args ys) := by
    rw [args,←eaten.tail.source,split_spaces]
  rw [next,typeLetter]
  simp only [isA,Bool.eq_false_iff.mpr no]
  rfl


end GWBasic.Proofs.Text.Defaults
