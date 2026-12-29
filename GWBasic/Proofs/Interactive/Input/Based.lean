import GWBasic.Proofs.Interactive.Input.Digit

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token spaces)
open Packed
open Expression (nextCall)
open Expression.Radix (Base Acc)
open Spec.Parser (unsigned digit)

variable {m : CPU.State} {gas stop n budget : Nat} {xs : Code} {x : Token} {r : Base} {d : Nat}

def literal (r : Base) (n : Nat) (xs : Code) : Field :=
  let (value,rest) := unsigned r.radix n xs
  if value ≥ 65536 then none else some (.integer value.toInt16,rest)

theorem literal_spaces (r : Base) (n : Nat) (xs : Code) :
    literal r n (spaces xs) = literal r n xs := by
  simp only [literal,Expression.Radix.skipSpaces]

theorem literal_over (r : Base) (bad : 65536 ≤ n) (xs : Code) : literal r n xs = none := by
  have high := Nat.le_trans bad (Expression.Radix.monotone r xs n)
  simp [literal,high]

private theorem stopped (ok : Store.CodeOK xs) (clean : spaces xs = xs)
    (last : Expression.Radix.decode r (head xs) = none) (fit : n < 65536) :
    literal r n xs = some (.integer n.toInt16,xs) := by
  have done : unsigned r.radix n xs = (n,xs) := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      have free : x ≠ .char ' ' := by intro e; subst x; exact space_free _ xs clean
      have empty : digit r.radix x = none := by
        rw [head_cons] at last
        cases x with
        | char c =>
          have eq : (Store.tag (.char c)).toNat = c.toNat := Store.printable_byte (ok c (by simp))
          rwa [Expression.Radix.decode,eq,Char.ofNat_toNat] at last
        | _ => rfl
      rw [unsigned,empty] <;> first | rfl | exact free
  simp [literal,done,Nat.not_le.mpr fit]

private theorem stepDigit (ok : Store.CodeOK xs) (h : Expression.Radix.decode r (head xs) = some d) :
    ∃ c ys, xs = .char c :: ys ∧ literal r n xs = literal r (n*r.radix+d) ys := by
  have range := Expression.Radix.range h
  obtain ⟨ys,e⟩ := (head_char (b := head xs) ok (by omega) (by omega)).mp rfl
  refine ⟨_,ys,e,?_⟩
  generalize head xs = b at *
  subst xs
  have ne : Token.char (Char.ofNat b.toNat) ≠ .char ' ' := by
    intro eq
    have same := congrArg Char.toNat (Token.char.inj eq)
    rw [Reader.char_code,show ' '.toNat = 32 from rfl] at same
    omega
  unfold Expression.Radix.decode at h
  simp only [literal]
  rw [unsigned,h] <;> first | rfl | exact ne

private theorem delimiter (ok : Store.CodeOK xs) :
    head xs = 0 ∨ head xs = 44 ↔ separator xs := by
  rw [head_zero ok,head_char (b := 44) ok (by decide) (by decide)]
  rfl

private theorem done (cur : At stop xs m) (a : Acc r n m) (fit : n < 65536)
    (pass : passId m) (positive : m.get .X5 = 0) (endAt : separator xs)
    (lo : budget+cost xs+390 ≤ gas) :
    Reading budget stop m (literal r n xs) (exec gas pc%L.basedEnd m) := by
  have eq : literal r n xs = some (.integer n.toInt16,xs) := by
    rcases endAt with rfl | ⟨tail,rfl⟩
    · exact stopped cur.ok rfl (by cases r <;> rfl) fit
    · exact stopped cur.ok rfl (by cases r <;> rfl) fit
  obtain ⟨k,rfl⟩ := splitGas gas 9
  obtain ⟨g,b,left,run,fr,val⟩ := Expression.Radix.word a fit k
  obtain ⟨j,t,low,finish,ft,held⟩ := endAtom (sign := false) (passKeep pass fr) val
    ((fr.reg _ (by decide)).trans positive) (by omega : budget+cost xs+381 ≤ g)
  exact .done low (run.trans finish) ((fr.weaken (by decide)).trans (ft.weaken (by decide)))
    eq ((cur.keep fr).keep ft) held

private theorem test (cur : At stop xs m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4) pc%L.fieldDigit_4 m =
      exec g (if head xs = 0 ∨ head xs = 44 then pc%L.basedEnd else pc%L.fieldDigit_20) t ∧
      Frame m t [] := by
  have chain : Test.Chain .X1 pc%L.fieldDigit_20 pc%L.fieldDigit_4
      [⟨.eq,0,pc%L.basedEnd⟩,⟨.eq,44,pc%L.basedEnd⟩] := by
    test_chain L.fieldDigit_4 to L.fieldDigit_20
  obtain ⟨g,t,left,fr,run⟩ := chain.run m gas
  have eq : ∀ b : UInt8, Test.select pc%L.fieldDigit_20 (CPU.widen b)
      [⟨.eq,0,pc%L.basedEnd⟩,⟨.eq,44,pc%L.basedEnd⟩] =
      (if b = 0 ∨ b = 44 then pc%L.basedEnd else pc%L.fieldDigit_20) := by decide +kernel
  rw [cur.val,eq] at run
  exact ⟨g,t,left,run,fr⟩

/-- Consume one byte for the base marker or previous digit, then
inspect the next digit. Every recursive call strictly shortens the row. -/
theorem digits (limit : Nat) (len : xs.length ≤ limit) (cur : At stop (x::xs) m)
    (one : (tokenBytes x).length = 1) (a : Acc r n m) (base : r ≠ .decimal)
    (fit : n < 65536) (pass : passId m) (positive : m.get .X5 = 0)
    (lo : budget+cost (x::xs)+390 ≤ gas) :
    Reading budget stop m (literal r n xs) (exec gas pc%L.fieldDigit m) := by
  induction limit generalizing x xs m n gas with
  | zero | succ _ ih =>
    have diff : cost (x::xs) = 40 + cost xs := by unfold cost; rw [size_cons,one]; omega
    have ch := charge cur.ok.tail
    obtain ⟨j,rfl⟩ : ∃ j, gas = j+5+leading (packed xs)*5+1+1 :=
      ⟨gas-(7+leading (packed xs)*5),by omega⟩
    obtain ⟨b,step,fb,after⟩ := nextCall cur.toBuffer cur.ptr one pc%L.fieldDigit_4 j
    change exec _ _ (m.put .X30 pc%L.fieldDigit_4) = _ at step
    obtain ⟨k,rfl⟩ := splitGas j 4
    obtain ⟨g,c,left,run,fc⟩ := test after k
    rw [more (step%L.fieldDigit _),step,run,← literal_spaces r n xs]
    have fr := fb.trans (fc.weaken (by decide))
    have atC := after.keep fc
    have acc := a.keep fr
    have pos := (fr.reg .X5 (by decide)).trans positive
    by_cases sep : head (spaces xs) = 0 ∨ head (spaces xs) = 44
    · rw [ite_eq_left sep]
      exact (done atC acc fit (passKeep pass fr) pos ((delimiter atC.ok).mp sep)
        (by omega : budget+cost (spaces xs)+390 ≤ g)).before rfl fr
    rw [ite_eq_right sep]
    obtain ⟨l,rfl⟩ := splitGas g 9
    obtain ⟨i,u,spare,decodeRun,fu,decoded⟩ := decodeDigit atC.val (acc.ready base) l
    rw [decodeRun]
    have f : Frame m u atomRegs := (fr.weaken (by decide)).trans (fu.weaken (by decide))
    cases dec : Expression.Radix.decode r (head (spaces xs)) with
    | none =>
      rw [stopped atC.ok (spaces_twice xs) dec fit]
      refine .bad (g := i) (t := u) (by omega) rfl (f.weaken (by decide)) ?_
      intro v rest eq
      cases eq
      exact mt (delimiter atC.ok).mpr sep
    | some d =>
      obtain ⟨c,ys,eq,parse⟩ := stepDigit (n := n) atC.ok dec
      rw [parse]
      have size := show (spaces xs).length ≤ xs.length from (List.dropWhile_suffix _).length_le
      rw [eq,List.length_cons] at size
      obtain ⟨p,rfl⟩ := splitGas i 5
      obtain ⟨z,t,remain,moreDigits,ft,acc'⟩ := accumulate (acc.keep fu) base fit
        (decoded d dec) (Expression.Radix.small dec) p
      simp only [Option.isSome_some,ite_true,moreDigits]
      have all : Frame m t atomRegs := f.trans (ft.weaken (by decide))
      by_cases good : n*r.radix+d < 65536
      · rw [ite_eq_left good]
        have atT := (atC.keep fu).keep ft
        rw [eq] at atT ch
        have positive' := (all.reg .X5 (by decide)).trans positive
        first
        | omega
        | exact (ih (by omega) atT rfl acc' good (passKeep pass all) positive'
            (by omega : budget+cost (.char c :: ys)+390 ≤ z)).before rfl all
      rw [ite_eq_right good,literal_over r (Nat.le_of_not_gt good)]
      exact .bad (by omega) rfl (all.weaken (by decide)) noneBad

end GWBasic.Proofs.Interactive.Entry.Flow.Input
