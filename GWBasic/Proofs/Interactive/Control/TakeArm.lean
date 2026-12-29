import GWBasic.Proofs.Interactive.Control.GoTo

namespace GWBasic.Proofs.Interactive.Entry.Flow.Conditional

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token spaces lineNumber)
open Spec.Parser (skipSeparators)
open Reader (digit)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop : Nat} {xs : Code}

/-! A line target at the start of an IF arm is read before the statement
is split. Prove it has the same number as the ordinary GOTO argument. -/
private theorem numberMore (xs a b : Code) (n : Nat) :
    (lineNumber.readMore n xs a).1 = (lineNumber.readMore n (splitArgs xs).1 b).1 := by
  induction xs generalizing a b n with
  | nil => simp [splitArgs,Spec.Parser.splitStatement.split,lineNumber.readMore]
  | cons x xs ih =>
    by_cases large : n ≥ 6553
    · simp [lineNumber.readMore.eq_def,large]
    by_cases endArg : x = .char ':' ∨ x = .char '\'' ∨ x = .char '"'
    · rcases endArg with rfl | rfl | rfl <;>
        simp [splitArgs,Spec.Parser.splitStatement.split,lineNumber.readMore,large,Token.digit?,Char.isDigit]
    simp only [not_or] at endArg
    rw [split_cons _ endArg.1 endArg.2.1 endArg.2.2]
    by_cases sp : x = .char ' '
    · subst x
      simp only [lineNumber.readMore,ite_eq_right large]
      exact ih a b n
    rw [lineNumber.readMore.eq_def,lineNumber.readMore.eq_def n (_ :: _) b]
    simp only [ite_eq_right large]
    split <;> first | contradiction | rfl | apply ih

theorem number (xs : Code) : (lineNumber xs).map Prod.fst = (lineNumber (splitArgs xs).1).map Prod.fst := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    by_cases endArg : x = .char ':' ∨ x = .char '\'' ∨ x = .char '"'
    · rcases endArg with rfl | rfl | rfl <;> rfl
    simp only [not_or] at endArg
    rw [split_cons _ endArg.1 endArg.2.1 endArg.2.2]
    cases d : x.digit? with
    | none => simp [lineNumber,d]
    | some n => simpa [lineNumber,d] using numberMore xs xs (splitArgs xs).1 n

verify_pc L.selectedArm .. L.selectedArm_36

private def tests : List Test.Case :=
  [⟨.eq,0,pc%L.endLine⟩,⟨.eq,58,pc%L.skipSeparator⟩,⟨.lt,48,pc%L.nextStatement⟩,
   ⟨.ge,58,pc%L.nextStatement⟩]

private theorem choose : Test.Chain .X1 pc%L.selectedArm_32 pc%L.selectedArm tests := by
  test_chain L.selectedArm to L.selectedArm_32

private theorem targetPC : ∀ b : UInt8, Test.select pc%L.selectedArm_32 (CPU.widen b) tests =
    if digit b then pc%L.selectedArm_32 else if b = 58 then pc%L.skipSeparator
    else donePC false b := by decide +kernel

theorem inlineArm (h : Status s p stop m) (cur : Cursor stop xs m) (src : Reach xs)
    (free : spaces xs = xs) (enough : 66000 ≤ gas) :
    Sim (Spec.advance .terminal s {p with body := skipSeparators xs})
      (exec gas (if head xs = 58 then pc%L.skipSeparator else donePC false (head xs)) m) := by
  by_cases colon : head xs = 58
  · rw [ite_eq_left colon]
    obtain ⟨tail,rfl⟩ := (head_colon cur.ok).mp colon
    have size' : size (.char ':' :: tail) = 1 + size tail := size_cons _ _
    have bound := cur.bound
    have len := leading_size cur.ok.tail
    obtain ⟨g,rfl⟩ : ∃ g, gas = g+4+leading (packed tail)*6+1 :=
      ⟨gas-(5+leading (packed tail)*6),by omega⟩
    obtain ⟨u,skip,keep,cur'⟩ := (skipOne false).run cur rfl g
    obtain ⟨v,t,lo,run,fr,next⟩ := separators false cur' (space_free _)
      (by omega : 40000+6+11*size (spaces tail) ≤ g)
    rw [space_skip] at run next
    have seq : exec (g+4+leading (packed tail)*6+1) pc%L.skipSeparator m =
        exec v (donePC false (head (skipSeparators tail))) t := skip.trans run
    rw [seq]
    have active := (h.keep keep).keep fr
    exact separated active.active active.place src.tail.separators next (clean tail) lo
  have eq : skipSeparators xs = xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      have ne : x ≠ .char ':' := fun eq => colon (by rw [eq]; rfl)
      have sp : x ≠ .char ' ' := by
        intro eq; subst x
        exact space_free _ _ free
      simp [skipSeparators,ne,sp]
  rw [ite_eq_right colon,eq]
  exact separated h.active h.place src cur free (by omega)

theorem takeArm (h : Status s p stop m) (cur : Cursor stop xs m) (src : Reach xs)
    (free : spaces xs = xs) (enough : 707000 ≤ gas) :
    Sim (Spec.takeArm .terminal s p xs) (exec gas pc%L.selectedArm m) := by
  obtain ⟨j,rfl⟩ := splitGas gas 8
  obtain ⟨k,t,fuel,run,fr,next⟩ := cur.tests choose j
  rw [targetPC] at run
  have code : exec (j+8) pc%L.selectedArm m = _ := run
  rw [code,Spec.takeArm]
  have ref := number xs
  by_cases d : digit (head xs)
  · rw [ite_eq_left d]
    obtain ⟨i,rfl⟩ := splitGas k 1
    obtain ⟨g,b,y,n,spare,read,status,_,small,val,⟨tail,spec,_⟩,_,_⟩ :=
      readCall (h.keep fr) next d pc%L.selectedArm_36 (by omega : 677101 + 29839 ≤ i)
    rw [spec] at ref
    obtain ⟨rest,eq⟩ : ∃ rest, lineNumber xs = some (n,rest) := by
      cases eq : lineNumber xs with
      | none => rw [eq] at ref; contradiction
      | some pair =>
        rw [eq,Option.map_some,Option.map_some,Option.some.injEq] at ref
        change pair.fst = n at ref
        exact ⟨pair.2,by rw [← ref]⟩
    rw [eq,more (step%L.selectedArm_32 _)]
    obtain ⟨l,rfl⟩ := splitGas g 1
    have enter : exec i pc%L.readLineNumber (t.put .X30 pc%L.selectedArm_36) =
        exec (l+1) pc%L.selectedArm_36 b := read
    rw [enter,more (step%L.selectedArm_36 _)]
    exact jump (p := p) status.active status.place small val (by omega)
  rw [reference_none cur.ok d] at ref
  have none : lineNumber xs = none := by simpa using ref
  rw [ite_eq_right d,none]
  exact inlineArm (h.keep fr) next src free (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Conditional
