import GWBasic.Proofs.Interactive.Listing.Correction

/-! DATA skips characters while tracking quotes. Even a packed
zero must never be treated as an end-of-line byte. The lexical
invariant proves there are no packed operands inside these fields. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)

open Spec (Token)
open Spec.Parser (splitStatement skipSeparators)
open Lexical (field)

verify_pc L.data .. L.dataString_28

namespace Data

def loop (q : Bool) : Int64 := if q then pc%L.dataString else pc%L.data
def check (q : Bool) : Int64 := if q then pc%L.dataString_12 else pc%L.data_12

def next (q : Bool) (b : UInt8) : Int64 :=
  if b = 0 then pc%L.endLine
  else if !q && b == 58 then pc%L.afterStatement
  else loop (if b = 34 then !q else q)

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

variable {x : Token}

private theorem consume (q : Bool) (cur : Cursor stop (x :: xs) m)
    (one : (tokenBytes x).length = 1) (gas : Nat) :
    ∃ t, exec (gas+3) (loop q) m = exec gas (check q) t ∧
      Frame m t scanRegs ∧ Cursor stop xs t := by
  have pos := cur.toBuffer.nextPtr cur.ptr one
  have buf := cur.toBuffer.tail
  suffices ∃ t, exec (gas+3) (loop q) m = exec gas (check q) t ∧ Frame m t scanRegs ∧
      t.get .X4 = .ofNat 64 (address stop xs) ∧ t.get .X1 = CPU.widen (head xs) by
    obtain ⟨t, run, fr, a, b⟩ := this
    exact ⟨t, run, fr, buf.keep fr.mem, a, b⟩
  cases q <;> simp only [loop, check, ite_true, Bool.false_eq_true, ite_false]
  all_goals
    first | execute_pc L.data .. L.data_8 | execute_pc L.dataString .. L.dataString_8
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · simp [get_put]; exact pos
    · simp [get_put, read_put]
      rw [show m.get .X4 + 1#64 = _ from pos, small_mask buf.fits, buf.read]

private def plain : List Test.Case := [⟨.eq, 0, pc%L.endLine⟩, ⟨.eq, 58, pc%L.afterStatement⟩, ⟨.ne, 34, pc%L.data⟩]
private def quoted : List Test.Case := [⟨.eq, 0, pc%L.endLine⟩, ⟨.ne, 34, pc%L.dataString⟩]

private theorem atField : Test.Chain .X1 pc%L.dataString pc%L.data_12 plain := by
  test_chain L.data_12 to L.dataString

private theorem atString : Test.Chain .X1 pc%L.dataString_28 pc%L.dataString_12 quoted := by
  test_chain L.dataString_12 to L.dataString_28

private theorem step (q : Bool) (cur : Cursor stop (x :: xs) m)
    (one : (tokenBytes x).length = 1) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+9) (loop q) m = exec g (next q (head xs)) t ∧
      Frame m t scanRegs ∧ Cursor stop xs t := by
  obtain ⟨a, read, fr, tail⟩ := consume q cur one (gas+6)
  cases q with
  | false =>
    have select : ∀ b : UInt8, Test.select pc%L.dataString (CPU.widen b) plain = next false b := by decide +kernel
    obtain ⟨g, t, lo, test, keep, after⟩ := tail.tests atField gas
    rw [select] at test
    exact ⟨g, t, lo, read.trans test, fr.trans (keep.weaken (by decide)), after⟩
  | true =>
    have select : ∀ b : UInt8, Test.select pc%L.dataString_28 (CPU.widen b) quoted =
        if b = 34 then pc%L.dataString_28 else next true b := by decide +kernel
    obtain ⟨g, t, lo, test, keep, after⟩ := tail.tests atString (gas+2)
    rw [select] at test
    have saved := fr.trans (keep.weaken (by decide))
    by_cases close : head xs = 34
    · rw [ite_eq_left close] at test
      obtain ⟨k, rfl⟩ := splitGas g 1
      rw [close]
      exact ⟨k, t, by omega, read.trans (test.trans (more (step%L.dataString_28 t))), saved, after⟩
    · rw [ite_eq_right close] at test
      exact ⟨g, t, by omega, read.trans test, saved, after⟩

private theorem field_next {c : Char} (q : Bool) (ok : Store.CodeOK (.char c :: xs)) :
    next q (head (.char c :: xs)) =
      if !q && c == ':' then pc%L.afterStatement else loop (if c == '"' then !q else q) := by
  have eq (b : UInt8) (lo : 32 ≤ b.toNat) (hi : b.toNat ≤ 126) :
      head (.char c :: xs) = b ↔ c = Char.ofNat b.toNat := by
    rw [head_char ok lo hi]
    simp
  have quote : head (.char c :: xs) = 34 ↔ c = '"' := eq _ (by decide) (by decide)
  have colon : head (.char c :: xs) = 58 ↔ c = ':' := eq _ (by decide) (by decide)
  simp only [next, head_zero ok, List.cons_ne_nil, ite_false, Bool.and_eq_true, beq_iff_eq,
    quote, colon]

private theorem read (q : Bool) (h : Active s loc m)
    (place : Place s.work m stop loc lines)
    (shape : Shape (field q) xs) (cur : Cursor stop (x :: xs) m)
    (bound : weight xs ≤ capacity) (one : (tokenBytes x).length = 1) (enough : 66009 + 9 * size xs ≤ gas) :
    Sim (Spec.advance .terminal s ⟨loc, (splitStatement.split true q xs).2, lines⟩)
      (exec gas (loop q) m) := by
  induction xs generalizing x m gas q with
  | nil =>
    obtain ⟨k, rfl⟩ := splitGas gas 9
    obtain ⟨g, t, left, run, fr, tail⟩ := step q cur one k
    rw [run, next, ite_eq_left (show head [] = 0 from rfl)]
    exact endLine (h.keep fr) (place.keep (fr.reg _ (by decide)) rfl) tail.toBuffer tail.ptr (by omega)
  | cons y ys ih =>
    obtain ⟨c, rfl⟩ := shape.literal (by cases q <;> decide)
    have small : weight ys ≤ capacity := Nat.le_trans (weight_le (List.suffix_cons _ _)) bound
    have len : size (.char c :: ys) = 1 + size ys := size_cons _ _
    obtain ⟨k, rfl⟩ := splitGas gas 9
    obtain ⟨g, t, left, run, fr, tail⟩ := step q cur one k
    have active := h.keep fr
    have here := place.keep (fr.reg _ (by decide)) (v := s.work) rfl
    have after := shape.step
    rw [run, field_next q tail.ok, splitStatement.split]
    simp only [Bool.and_eq_true, beq_iff_eq, Token.char.injEq, Bool.not_true, Bool.false_eq_true,
      and_false, false_and, ite_false]
    split
    · rename_i eq
      obtain ⟨a, b⟩ := eq
      cases q <;> try contradiction
      subst c
      have rest : Shape .code ys := after
      exact afterStatement active here (Reach.separators ⟨rest, small⟩) tail .colon (by omega)
    · rename_i ne
      have mode : Lexical.stepMode (field q) (.char c) = field (if c = '"' then !q else q) := by
        cases q <;> by_cases quote : c = '"' <;> simp [field, Lexical.stepMode, quote] at ne ⊢
        split <;> simp_all
      rw [mode] at after
      exact ih _ active here after tail small rfl (by omega)

end Data

theorem dataCommand : Handle (.keyword .data) := by
  intro s p stop gas m xs h start _ cur enough
  have shape := h.tokens start
  have fields : Shape (field false) xs := shape.shape.step
  have parsed : Spec.parseStatement p.body = .ok (.skip, (splitStatement.split true false xs).2) := by
    rw [Spec.parseStatement, start, splitStatement, splitStatement.split]
    · rfl
    all_goals simp
  have bound : size xs ≤ 2295 := Nat.le_trans (size_le (List.suffix_cons _ _)) cur.bound
  rw [Spec.execute, parsed]
  exact Data.read false h.active h.place fields cur (Nat.le_trans (weight_le (List.suffix_cons _ _)) shape.bound) rfl (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow
