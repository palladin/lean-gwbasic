import GWBasic.Proofs.Text.NumericInput.Point
import GWBasic.Proofs.Text.NumericInput.Based

/-! Dispatch raw answer tokens directly. A packed text keyword expands to letters, which cannot start an INPUT literal. -/

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Screen (Aligned)
variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value}
open Core
open Entry (Frame get_put get_compared compared compared_eq compared_ge located leading splitGas)
open Entry.Flow.Input (passId passKeep signed atomRegs fieldRegs Field Malformed noneBad)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more nextRegs)
open Kraken.AArch64 (XReg)
variable {s t u : CPU.State} {b : UInt8} {gas last n k : Nat} {pc dst next : Int64}
  {neg : Bool} {rs : List XReg} {field : Field}
open Entry.Flow.Input (atom radix)
open Expression.Temps (Init)
open Entry.Flow (head_cons)
open Entry.Store (tag)

verify_text L.fieldAtom .. L.fieldAtom_80

private def tests : List Entry.Test.Case :=
  [⟨.eq,0,textpc%L.inputMagnitude⟩,⟨.eq,44,textpc%L.inputMagnitude⟩,
   ⟨.eq,11,textpc%L.inputRadix⟩,⟨.eq,12,textpc%L.inputRadix⟩,
   ⟨.eq,28,textpc%L.loadNumber⟩,⟨.eq,29,textpc%L.singleToken⟩,
   ⟨.eq,31,textpc%L.doubleToken⟩,⟨.eq,46,textpc%L.barePoint⟩]

private def entry (xs : Code) :=
  Entry.Test.select textpc%L.fieldAtom_80 (CPU.widen (head xs)) tests

private theorem reject :
    Reading (450 + cost xs) last textpc%L.fieldAtom_80 s none :=
  .bad ((Path.step (textstep%L.fieldAtom_80 s)).extend (by omega)) .refl noneBad

private theorem notLiteral (h : Tokens (.char c :: xs)) (comma : c ≠ ',') (point : c ≠ '.') :
    atom neg (unpack (.char c :: xs)) = none := by
  have table : ∀ b : UInt8, b ≠ 44 → b ≠ 46 →
      let ys := Record.expandByte (Char.ofNat b.toNat)
      !ys.isEmpty ∧ (match ys.headD (.char ' ') with
        | .char d => d != ',' && d != '.'
        | _ => false) = true := by decide +kernel
  have eq := Entry.Store.Extended.printable_byte (h.ok c (by simp))
  specialize table c.toNat.toUInt8 (by intro e;rw [e] at eq; exact comma (by rw [←Char.ofNat_toNat c,←eq];rfl))
    (by intro e;rw [e] at eq; exact point (by rw [←Char.ofNat_toNat c,←eq];rfl))
  rw [eq,Char.ofNat_toNat] at table
  change atom neg (Record.expandByte c ++ unpack xs) = none
  cases e : Record.expandByte c with
  | nil => rw [e] at table;contradiction
  | cons a ys =>
    rw [e] at table
    have := table.2
    cases a with
    | char d =>
      change (d != ',' && d != '.') = true at this
      simp at this
      simp [atom,this.1,this.2]
    | _ => contradiction

private theorem selectAtom (h : Normalized xs) (cur : Cursor last (packed xs) s)
    (init : Init s) (pass : passId s) (flag : s.get .X5 = if neg then 1 else 0)
    (unsigned : radix (unpack xs) → neg = false) :
    Reading (450 + cost xs) last (entry xs) s (atom neg (unpack xs)) := by
  cases xs with
  | nil => exact blank h cur init pass flag
  | cons x xs =>
    have plain : ∀ b : UInt8, 32 ≤ b.toNat → Entry.Test.select textpc%L.fieldAtom_80 (CPU.widen b) tests =
        if b = 44 then textpc%L.inputMagnitude else if b = 46 then textpc%L.barePoint else textpc%L.fieldAtom_80 :=
      by decide +kernel
    cases x with
    | numeric v =>
      have pc : entry (.numeric v :: xs) = Expression.Number.entry v.kind := by
        unfold entry;rw [head_cons];cases v <;>rfl
      rw [pc]
      exact numeric h cur init pass flag
    | hex =>
      rw [unsigned rfl] at flag ⊢
      exact based h cur init pass flag (base:=.hex) (.inl ⟨rfl,rfl⟩)
    | octal =>
      rw [unsigned rfl] at flag ⊢
      exact based h cur init pass flag (base:=.octal) (.inr ⟨rfl,rfl⟩)
    | keyword k =>
      have high := Entry.Flow.high_keyword k
      change 128 ≤ (tag (.keyword k)).toNat at high
      unfold entry
      rw [head_cons,plain _ (by omega),ite_eq_right (by intro e;rw [e] at high;contradiction),
        ite_eq_right (by intro e;rw [e] at high;contradiction)]
      exact reject
    | char c =>
      have low := (h.tokens.ok c (by simp)).1
      have eq : (tag (.char c)).toNat = c.toNat := Entry.Store.Extended.printable_byte (h.tokens.ok c (by simp))
      unfold entry
      rw [head_cons,plain _ (by omega)]
      by_cases comma : c = ','
      · subst c;rw [ite_eq_left (by decide)];exact blank h cur init pass flag
      have nc : tag (.char c) ≠ 44 := by
        intro e;rw [e] at eq;exact comma (by rw [←Char.ofNat_toNat c,←eq];rfl)
      rw [ite_eq_right nc]
      by_cases dot : c = '.'
      · subst c;rw [ite_eq_left (by decide)];exact point h cur init pass flag
      have nd : tag (.char c) ≠ 46 := by
        intro e;rw [e] at eq;exact dot (by rw [←Char.ofNat_toNat c,←eq];rfl)
      rw [ite_eq_right nd,notLiteral h.tokens comma dot]
      exact reject

theorem readAtom (h : Normalized xs) (cur : Cursor last (packed xs) s)
    (pass : passId s) (flag : s.get .X5 = if neg then 1 else 0)
    (unsigned : radix (unpack xs) → neg = false) :
    Reading (470 + cost xs) last textpc%L.fieldAtom s (atom neg (unpack xs)) := by
  have chain : Entry.Test.Checks exec .X1 textpc%L.fieldAtom_80 textpc%L.fieldAtom_16 tests := by
    text_chain L.fieldAtom_16 to L.fieldAtom_80
  let a := (((s.put .X15 2).put .X14 0).put .X17 0).put .X23 0
  have fa : Frame s a [.X15,.X14,.X17,.X23] := by unfold a; keep_registers
  obtain ⟨t,ft,run⟩ := Path.test chain a
  have f := fa.trans (ft.weaken (by decide))
  have init : Init t := by
    constructor <;> rw [ft.reg _ (by decide)] <;> simp [a,get_put]
  rw [fa.reg _ (by decide),cur.head] at run
  have path : Path 20 textpc%L.fieldAtom s (entry xs) t :=
    (steps% L.fieldAtom .. L.fieldAtom_12 from s).add run
  exact (selectAtom h (keep cur f) init (passKeep pass f) ((f.reg _ (by decide)).trans flag)
    unsigned).before path f (by omega)

end GWBasic.Proofs.Text.NumericInput
