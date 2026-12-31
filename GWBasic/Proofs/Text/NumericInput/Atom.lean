import GWBasic.Proofs.Text.NumericInput.Radix
import GWBasic.Proofs.Text.NumericInput.Reading

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Core
open Entry (Frame get_put get_compared compared compared_eq)
open Entry.Flow.Input (passId passKeep signed atomRegs Field noneBad)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more)

variable {xs ys : Code} {x : Token} {c : Char} {v : Value} {s t : CPU.State} {b : UInt8}
  {last k : Nat} {pc dst : Int64} {neg : Bool} {field : Field}

/-! The radix prefix sets the accumulator to base 8 or 16. The scanner proof tells the field reader exactly how many digits it must consume. -/

section
open Entry.Flow.Expression.Radix (Base Acc)
open Entry.Flow.Input (literal atom)
open Expression.Radix (seq prefixed)
open Expression.Temps (Init)

variable {cs : List Char} {base : Base}

verify_text L.inputRadix .. L.inputRadix_12

private theorem selectBase (cur : Cursor last (packed (x::xs)) s)
    (init : Init s) (tag : prefixed base x) :
    ∃ t, Path 4 textpc%L.inputRadix s textpc%L.fieldDigit t ∧
      Frame s t [.X8] ∧ Acc base 0 t := by
  let a := compared (s.put .X8 8) .X1 12
  have fa : Frame s a [.X8] := (Frame.refl.put (by decide)).cmp
  have test := steps% L.inputRadix .. L.inputRadix_8 from s
  rcases tag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [ite_eq_right (by simp only [compared_eq,get_put,reduceCtorEq,ite_false,cur.head,packed,Statement.first_token];decide)] at test
    let d := a.put .X8 16
    have fd : Frame s d [.X8] := fa.put (by decide)
    exact ⟨d,extendStep test (textstep%L.inputRadix_12 a),fd,fun _ => by simp [d,get_put];rfl,
      (fd.reg _ (by decide)).trans init.width,(fd.reg _ (by decide)).trans init.sign,
      (fd.reg _ (by decide)).trans init.mantissa⟩
  · rw [ite_eq_left (by simp only [compared_eq,get_put,reduceCtorEq,ite_false,cur.head,packed,Statement.first_token];decide)] at test
    exact ⟨a,test.extend (by decide),fa,fun _ => by simp [a,get_compared,get_put];rfl,
      (fa.reg _ (by decide)).trans init.width,(fa.reg _ (by decide)).trans init.sign,
      (fa.reg _ (by decide)).trans init.mantissa⟩

theorem based (h : Normalized (x::xs)) (cur : Cursor last (packed (x::xs)) s)
    (init : Init s) (pass : passId s) (pos : s.get .X5 = 0) (tag : prefixed base x) :
    Reading (450 + cost (x::xs)) last textpc%L.inputRadix s (atom false (unpack (x::xs))) := by
  obtain ⟨cs,ys,span,rfl⟩ := Expression.Radix.based tag h.aligned
  obtain ⟨t,path,fr,acc⟩ := selectBase cur init tag
  have eq : atom false (unpack (x::seq cs ys)) = literal base 0 (unpack (seq cs ys)) := by
    rcases tag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  have which : base ≠ .decimal := by rcases tag with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have ptr : Cursor last (head (x::seq cs ys)::packed (seq cs ys)) t := by
    rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact keep cur fr
  rw [eq]
  exact (digits (h.afterDigits span) span h.tokens.tail ptr acc which (by decide) (passKeep pass fr)
    ((fr.reg _ (by decide)).trans pos)).before path fr (by have := cost_tail x (seq cs ys);omega)

end

/-! An omitted value is integer zero. A stand-alone decimal point is single-precision zero. -/

section
open Expression.Temps (Init)

theorem blank (h : Normalized xs) (cur : Cursor last (packed xs) s)
    (init : Init s) (pass : passId s) (flag : s.get .X5 = if neg then 1 else 0) :
    Reading (450 + cost xs) last textpc%L.inputMagnitude s (some (.integer 0,unpack xs)) := by
  have zero : Holds s (.integer 0) := ⟨init.sign,init.width,by rw [init.mantissa];rfl⟩
  obtain ⟨t,path,fr,val⟩ := magnitude pass zero flag
  rw [show signed neg (.integer 0) = .integer 0 by cases neg <;> rfl] at val
  exact .done (by omega) path (fr.weaken (by decide)) rfl h (keep cur fr) val

theorem point (h : Normalized (.char '.'::xs)) (cur : Cursor last (packed (.char '.'::xs)) s)
    (init : Init s) (pass : passId s) (flag : s.get .X5 = if neg then 1 else 0) :
    Reading (450 + cost (.char '.'::xs)) last textpc%L.barePoint s
      (some (signed neg (.single ⟨0⟩), spaces (unpack xs))) := by
  have tail := h.tail (Expression.Number.afterPoint h.aligned)
  let a := s.put .X15 4
  have fa : Frame s a [.X15] := Frame.refl.put (by decide)
  have zero : Holds a (.single ⟨0⟩) := by
    refine ⟨(fa.reg _ (by decide)).trans init.sign, ?_, (fa.reg _ (by decide)).trans init.exponent, ?_⟩
    · simp [a,get_put]; rfl
    · rw [fa.reg _ (by decide),init.mantissa];rfl
  obtain ⟨b,step,fb,here⟩ := advance (dst:=textpc%L.barePoint_8) (b:=46) tail (keep cur fa)
    (textstep%Expression.Number.L.barePoint_4 a)
  have start := extendStep ((Path.step (textstep%Expression.Number.L.barePoint s)).add step)
    (textstep%Expression.Number.L.barePoint_8 b)
  have f : Frame s b atomRegs := (fa.weaken (by decide)).trans (fb.weaken (by decide))
  obtain ⟨t,path,ft,held⟩ := endAtom (passKeep pass f) (zero.frame fb)
    ((f.reg _ (by decide)).trans flag)
  rw [tail.source]
  exact .done (by have := cost_tail (.char '.') xs;omega) (start.add path)
    ((f.weaken (by decide)).trans (ft.weaken (by decide))) rfl tail (keep here ft) held

end

/-! Dispatch raw answer tokens directly. A packed text keyword expands to letters, which cannot start an INPUT literal. -/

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
