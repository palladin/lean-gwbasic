import GWBasic.Proofs.Text.Expression.Radix.Boundary
import GWBasic.Proofs.Text.Expression.Radix.Based
import GWBasic.Proofs.Text.Expression.Radix.Decimal

namespace GWBasic.Proofs.Text.Expression.Radix

open Interactive
open Interactive.Entry.Flow (packed head size)
open Interactive.Entry.Flow.Expression.Radix (Base range small)
open Statement (Cursor)
open Spec (Code Token spaces)
open Control (Tokens)

variable {xs : Code} {cs : List Char} {c : Char} {base : Base} {n : Nat}

/-! The two source readers agree on how to accumulate digits. The limit
is 32768 for decimal and 65536 for an unsigned hexadecimal or octal word. -/

section
open Spec.Parser (digit unsigned)
open Spec.Expression (basedDigits)
open Interactive.Entry.Flow.Expression.Radix (skipSpaces)

theorem Span.asDecimal (s : Span .decimal cs xs) (valid : Tokens xs) (n : Nat) :
    unsigned 10 n (args (seq cs xs)) = (value .decimal n cs,args (spaces xs)) := by
  induction cs generalizing n with
  | nil =>
    change unsigned 10 n (args xs) = (n,args (spaces xs))
    have skip := skipSpaces .decimal n (args xs)
    rw [Base.radix,←trimmed valid] at skip
    rw [←skip]
    cases eq : args (spaces xs) with
    | nil => rfl
    | cons t ts =>
      have free : t ≠ .char ' ' := by
        intro e
        subst t
        rw [trimmed valid] at eq
        exact Interactive.Entry.Flow.space_free _ _ eq
      rw [Spec.Parser.unsigned]
      · rw [show digit 10 t = none from s.noDigit eq]
      · exact fun h => free h
  | cons c cs ih =>
    obtain ⟨d,test,_⟩ := s.first
    rw [s.split.1,Spec.Parser.unsigned]
    · rw [value,test]
      change digit 10 (.char c) = some d at test
      rw [test]
      exact ih s.tail _
    · simpa using s.properties.2.1

theorem Span.asBased (s : Span base cs xs) (ne : base ≠ .decimal) (valid : Tokens xs) (n : Nat) :
    basedDigits base.radix n (args (seq cs xs)) = (value base n cs,args (spaces xs)) := by
  induction cs generalizing n with
  | nil =>
    change basedDigits base.radix n (args xs) = (n,args (spaces xs))
    rw [trimmed valid]
    cases eq : args xs with
    | nil => rfl
    | cons t ts =>
      have endAt : args (final base xs) = t::ts := by rw [final,ite_eq_right ne,eq]
      rw [Spec.Expression.basedDigits,s.noDigit endAt]
  | cons c cs ih =>
    obtain ⟨d,test,_⟩ := s.first
    rw [s.split.1,Spec.Expression.basedDigits,test,value,test]
    exact ih s.tail _

def result (base : Base) (v : Nat) (xs : Code) : Spec.Action (Spec.Datum × Code) :=
  if v < base.limit then pure (.num (.integer v.toInt16),args (spaces xs))
  else throw (.basic .overflow)

variable {w : Spec.Workspace} {t : Token}

theorem Span.tagged (s : Span base cs xs) (tag : prefixed base t) (valid : Tokens xs) (n : Nat) :
    Spec.Expression.primary w (n+1) (args (t :: seq cs xs)) =
      result base (value base 0 cs) xs := by
  have ne : base ≠ .decimal := by rcases tag with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have body : Spec.Expression.based base.radix (args (seq cs xs)) = result base (value base 0 cs) xs := by
    have limit : base.limit = 65536 := by cases base <;> first | contradiction | rfl
    simp only [Spec.Expression.based,s.asBased ne valid,result,limit]
    split <;> split <;> first | rfl | omega
  rcases tag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rw [show args (_ :: seq cs xs) = _ :: args (seq cs xs) by rfl, Spec.Expression.primary] <;> exact body

theorem Span.plain (s : Span .decimal (c::cs) xs) (valid : Tokens xs) (n : Nat) :
    Spec.Expression.primary w (n+1) (args (seq (c::cs) xs)) =
      result .decimal (value .decimal 0 (c::cs)) xs := by
  have d := s.digits c (by simp)
  have table : ∀ b : UInt8, let x := Char.ofNat b.toNat
      (digit 10 (.char x)).isSome → x.isDigit ∧ x.isAlpha = false ∧ x ≠ '+' ∧ x ≠ '-' ∧ x ≠ '(' :=
    by decide +kernel
  specialize table c.toNat.toUInt8
  rw [Interactive.Entry.Store.printable_byte (s.printable c (by simp)),Char.ofNat_toNat] at table
  obtain ⟨num,a,plus,minus,par⟩ := table d
  have quote := s.properties.2.2.2.2
  have read := s.asDecimal valid 0
  rw [s.split.1] at read ⊢
  rw [Spec.Expression.primary]
  · simp only [a,num,Bool.false_eq_true,↓reduceIte,Spec.Parser.primary,read,result,Base.limit]
    by_cases small : value .decimal 0 (c::cs) < 32768 <;> simp only [small,↓reduceIte] <;> rfl
  all_goals simp [plus,minus,par,quote]

end

/-! The two radix fetch sites differ only in their program counters.
After a space both jump to the signed-word conversion. -/

section
open Core AArch64
open Interactive.Entry (Frame get_put leading inspect read_put)
open Interactive.Entry.Scan.Extended (exec more)
open Control.Path (nextRegs)
open Control.Reference (keep)

variable {s t : CPU.State} {b : UInt8} {gas last : Nat} {pc : Int64}

verify_text L.basedMore .. L.basedSpace_20
verify_text L.based .. L.prefixSpace_20
verify_text L.integerDigit_24 .. L.integerDigit_24
verify_text L.skipSpace .. L.skipSpace_16

structure Fetch (pc blank : Int64) : Prop where
  read : ∀ g s, exec (g+5) pc s =
    let t := inspect (s.put .X4 (s.get .X4+1))
    exec g (if !t.equal then textpc%L.firstBasedDigit else blank) t
  done : ∀ g s, exec (g+1) blank s =
    exec g textpc%L.skipSpace (s.put .X30 (blank+4).toUInt64.toBitVec)
  exit : ∀ g s, exec (g+1) (blank+4) s = exec g textpc%L.basedEnd s

theorem initialFetch : Fetch textpc%L.skipBase textpc%L.prefixSpace_16 := by
  constructor
  · intro g s
    rw [more (textstep%L.skipBase _)]
    generalize s.put .X4 (s.get .X4+1) = t
    rw [more (textstep%L.prefixSpace _),more (textstep%L.prefixSpace_4 _),
      get_put,ite_eq_left rfl,read_put,more (textstep%L.prefixSpace_8 _),more (textstep%L.prefixSpace_12 _)]
    rfl
  · intro g s; exact more (textstep%L.prefixSpace_16 _)
  · intro g s; exact more (textstep%L.prefixSpace_20 _)

theorem laterFetch : Fetch textpc%L.basedMore textpc%L.basedSpace_16 := by
  constructor
  · intro g s
    rw [more (textstep%L.basedMore _)]
    generalize s.put .X4 (s.get .X4+1) = t
    rw [more (textstep%L.basedSpace _),more (textstep%L.basedSpace_4 _),
      get_put,ite_eq_left rfl,read_put,more (textstep%L.basedSpace_8 _),more (textstep%L.basedSpace_12 _)]
    rfl
  · intro g s; exact more (textstep%L.basedSpace_16 _)
  · intro g s; exact more (textstep%L.basedSpace_20 _)

theorem spacesLoop : SpaceSteps exec := by space_checks more

theorem Fetch.run {blank : Int64} (h : Fetch pc blank)
    (cur : Cursor last (b::packed xs) s) (valid : Tokens xs) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+12+leading (packed xs)*5) pc s =
      exec g (if head xs = 32 then textpc%L.basedEnd else textpc%L.firstBasedDigit) t ∧
      Frame s t nextRegs ∧ Cursor last (packed (spaces xs)) t := by
  let a := inspect (s.put .X4 (s.get .X4+1))
  have fa : Frame s a nextRegs := by unfold a inspect;keep_registers
  have here := (PointerAt.drop cur).cursor
  have eq : a.equal = true ↔ head xs = 32 := by
    change (a.get .X1 == 32) = true ↔ _
    rw [show a.get .X1 = CPU.widen (head xs) from here.head,beq_iff_eq]
    exact Interactive.Entry.Scan.byte_eq (v := 32)
  rw [show gas+12+leading (packed xs)*5 = gas+1+5+leading (packed xs)*5+1+5 by omega,h.read]
  dsimp only
  by_cases space : head xs = 32
  · rw [ite_eq_left space,ite_eq_right (by change ¬(!a.equal) = true;rw [eq.mpr space];decide),h.done]
    let z := a.put .X30 (blank+4).toUInt64.toBitVec
    have fz : Frame a z [.X30] := Frame.refl.put (by decide)
    have ptr : PointerAt last (packed xs) a := ⟨here.fits,here.size,here.data,here.ptr⟩
    obtain ⟨t,ft,atT,path⟩ := runSpaces spacesLoop (ptr.keep fz) (gas+1)
    rw [show CPU.returnPC z .X30 = blank+4 by unfold CPU.returnPC z;rw [get_put,ite_eq_left rfl]] at path
    rw [path,h.exit]
    rw [valid.bytes] at atT
    exact ⟨_,_,Nat.le_refl _,rfl,(fa.trans (fz.weaken (by decide))).trans (ft.weaken (by decide)),atT⟩
  · rw [ite_eq_right space,ite_eq_left (by change (!a.equal) = true;simpa using mt eq.mp space)]
    have trim : spaces xs = xs := by
      cases xs with
      | nil => rfl
      | cons x xs =>
        have ne : x ≠ .char ' ' := by intro e; subst x; exact space rfl
        simp [spaces,ne]
    rw [trim]
    exact ⟨_,_,by omega,rfl,fa,here⟩

end

/-! Advance one digit and return to the correct comparison site. -/

open Core AArch64
open Interactive.Entry (Frame get_put leading)
open Interactive.Entry.Packed (Holds)
open Interactive.Entry.Flow.Expression.Radix (Acc)
open Interactive.Entry.Scan.Extended (exec more)
open Interactive.Entry.Scan.Extended.Flow.Expression.Radix (word positive)
open Control.Path (nextRegs)
open Control.Reference (keep)
open Interactive.Entry.Scan.Extended.Flow.Expression.Radix.Base (test finishPC morePC)

variable {s t : CPU.State} {b : UInt8} {gas last : Nat} {pc : Int64}

def resumePC (base : Base) (xs : Code) :=
  if base ≠ .decimal ∧ head xs = 32 then textpc%L.basedEnd else test base

theorem Span.notBlank (span : Span base (c::cs) xs) : head (seq (c::cs) xs) ≠ 32 := by
  obtain ⟨_,_,digit,_⟩ := span.first
  have bounds := range digit
  intro eq;rw [eq] at bounds;contradiction

theorem Span.back (span : Span base (c::cs) xs) : resumePC base (seq (c::cs) xs) = test base := by
  simp [resumePC,span.notBlank]

theorem Span.cost (span : Span base (c::cs) xs) : leading (packed (seq (c::cs) xs)) = 0 := by
  have ne : c.toNat.toUInt8 ≠ 32 := span.notBlank
  change leading (c.toNat.toUInt8 :: packed (seq cs xs)) = 0
  simp [leading,ne]

theorem advance (base : Base) (cur : Cursor last (b::packed xs) s) (valid : Tokens xs) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+12+leading (packed xs)*5) (morePC base) s =
      exec g (resumePC base xs) t ∧ Frame s t nextRegs ∧ Cursor last (packed (spaces xs)) t := by
  by_cases dec : base = .decimal
  case neg =>
    have eq : morePC base = textpc%L.basedMore ∧
        resumePC base xs = (if head xs = 32 then textpc%L.basedEnd else textpc%L.firstBasedDigit) := by
      cases base <;> first | contradiction | simp [morePC,resumePC,test]
    rw [eq.1,eq.2]
    exact laterFetch.run cur valid gas
  subst base
  let a := s.put .X30 textpc%L.integerDigit_28
  let u := a.put .X4 (a.get .X4+1)
  have f : Frame s a [.X30] := Frame.refl.put (by decide)
  have fu : Frame s u nextRegs := (f.weaken (by decide)).put (by decide)
  have link : CPU.returnPC u .X30 = textpc%L.integerDigit_28 := by
    simp [u,a,CPU.returnPC,get_put];rfl
  obtain ⟨t,ft,atT,path⟩ := runSpaces spacesLoop (PointerAt.drop (keep cur f)) (gas+5)
  rw [link] at path
  rw [valid.bytes] at atT
  rw [show gas+12+leading (packed xs)*5 = gas+5+5+leading (packed xs)*5+1+1 by omega,
    morePC,more (textstep%L.integerDigit_24 s),more (textstep%Control.Path.L.nextChar a),path]
  exact ⟨_,_,by omega,rfl,fu.trans (ft.weaken (by decide)),atT⟩

theorem signed (a : Acc base n s) (fit : n < base.limit) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+9) (finishPC base) s = exec g textpc%L.atomEnd t ∧
      Frame s t [.X0,.X17,.X20,.X23] ∧ Holds t (.integer n.toInt16) := by
  by_cases dec : base = .decimal
  · subst base;exact ⟨_,_,by omega,rfl,.refl,positive a fit⟩
  have pc : finishPC base = textpc%L.basedEnd ∧ base.limit = 65536 := by
    cases base <;> first | contradiction | decide
  rw [pc.1]
  exact word a (by omega) gas

end GWBasic.Proofs.Text.Expression.Radix
