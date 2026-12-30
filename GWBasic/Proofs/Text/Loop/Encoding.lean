import GWBasic.Proofs.Text.Control.Tokens
import GWBasic.Proofs.Interactive.Loop.Encoding

/-! A packed text stream identifies its token list uniquely, including the extra reserved words. -/

namespace GWBasic.Proofs.Text.Loop

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed head size head_cons)
open Entry.Store.Extended (CodeOK tag tag_ok)
open Record (unpack)
open Spec (Code Token)
variable {xs ys zs : Code} {x y : Token} {s : CPU.State} {i : Nat}

private theorem charTag {c : Char} (a : Tokens (.char c :: xs)) (b : Tokens (y::ys))
    (eq : tag (.char c) = tag y) : y = .char c := by
  have allowed := a.ok c (by simp)
  have size : (tag y).toNat = c.toNat := by rw [←eq];exact Entry.Store.Extended.printable_byte allowed
  cases y with
  | char d =>
    have same := (Entry.Store.Extended.printable_byte (b.ok d (by simp))).symm.trans size
    rw [← Char.ofNat_toNat d,same,Char.ofNat_toNat]
  | keyword k =>
    have separate : ∀ k : Spec.Keyword, 126 < (keywordByte k).toNat ∧ ¬Statement.marker (keywordByte k) :=
      by intro k;cases k <;> decide +kernel
    obtain ⟨hi,no⟩ := separate k
    change (keywordByte k).toNat = c.toNat at size
    change c.toNat.toUInt8 = keywordByte k at eq
    rcases a.known c (by simp) with small | mark
    · omega
    exact False.elim (no (eq ▸ mark))
  | numeric v =>
    cases v <;> simp [tag,tokenBytes,Spec.Value.kind] at size <;> have := allowed.1 <;> omega
  | hex | octal => simp [tag,tokenBytes] at size;have := allowed.1;omega

private theorem token (a : Tokens (x::xs)) (b : Tokens (y::ys)) (eq : tag x = tag y) :
    (tokenBytes x).length = (tokenBytes y).length ∧ (tokenBytes x = tokenBytes y → x = y) := by
  by_cases left : ∃ c, x = .char c
  · obtain ⟨c,rfl⟩ := left
    rw [charTag a b eq]
    exact ⟨rfl,fun _ => rfl⟩
  by_cases right : ∃ c, y = .char c
  · obtain ⟨c,rfl⟩ := right
    rw [charTag b a eq.symm]
    exact ⟨rfl,fun _ => rfl⟩
  exact Entry.Flow.Loop.token (xs:=[]) (ys:=[])
    (fun c m => False.elim (left ⟨c,(List.mem_singleton.mp m).symm⟩))
    (fun c m => False.elim (right ⟨c,(List.mem_singleton.mp m).symm⟩)) eq

theorem unique (a : Tokens xs) (b : Tokens ys) (left : bytesAt s i (packed xs ++ [0]))
    (right : bytesAt s i (packed ys ++ [0])) : xs = ys := by
  refine Entry.Flow.Loop.uniqueOfToken Tokens.tail ?_ token a b left right
  intro xs h
  cases xs with
  | nil => exact iff_of_true rfl rfl
  | cons x xs => rw [head_cons];exact iff_of_false (tag_ok h.ok).1 (by simp)

theorem row (r : Row) : Tokens r.encoded.body := by
  refine ⟨Record.pack_ok _ _ ?_,Statement.valid r⟩
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  rw [Entry.Store.Printable,Entry.Reader.char_code]
  exact r.legal.printable b hb

end GWBasic.Proofs.Text.Loop
