import GWBasic.Proofs.Interactive.Control.SkipToken

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop.Search

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token)

variable {m : CPU.State} {gas stop budget : Nat} {xs : Code} {x : Token} {inList : Bool}

verify_pc L.scanLoop .. L.resetList_4
verify_pc L.foundNext .. L.foundNext_16
verify_pc L.matchingNext

def stopList (x : Token) :=
  x == .char ':' || x == .char '"' || x == .char '\'' ||
  x == .keyword .rem || x == .keyword .data

def choice (x : Token) (inList : Bool) : Int64 :=
  if x == .keyword .forLoop then pc%L.nestedFor
  else if x == .keyword .nextLoop || (inList && x == .char ',') then pc%L.foundNext
  else if inList && stopList x then pc%L.resetList
  else pc%L.scanLoop

def firstTests : List Test.Case :=
  [⟨.eq,0,pc%L.scanLoopLine⟩,⟨.eq,130,pc%L.nestedFor⟩,⟨.eq,131,pc%L.foundNext⟩]

def listTests : List Test.Case :=
  [⟨.eq,58,pc%L.resetList⟩,⟨.eq,34,pc%L.resetList⟩,⟨.eq,39,pc%L.resetList⟩,
   ⟨.eq,143,pc%L.resetList⟩,⟨.eq,132,pc%L.resetList⟩,⟨.eq,44,pc%L.foundNext⟩]

private theorem firstChain : Test.Chain .X1 pc%L.findNext_24 pc%L.findNext firstTests := by
  test_chain L.findNext to L.findNext_24

private theorem listChain : Test.Chain .X1 pc%L.findNext_80 pc%L.findNext_32 listTests := by
  test_chain L.findNext_32 to L.findNext_80

private theorem firstSelect (ok : Store.CodeOK (x :: xs)) :
    Test.select pc%L.findNext_24 (CPU.widen (head (x::xs))) firstTests =
      if x == .keyword .forLoop then pc%L.nestedFor
      else if x == .keyword .nextLoop then pc%L.foundNext else pc%L.findNext_24 := by
  have nz : CPU.widen (head (x::xs)) ≠ 0 := mt (Scan.byte_eq (v := 0)).mp
    (by rw [head_zero ok]; simp)
  have f : CPU.widen (head (x::xs)) = 130 ↔ x = .keyword .forLoop := by
    rw [head_cons]; exact (Scan.byte_eq (v := keywordByte .forLoop)).trans (tag_keyword ok)
  have e : CPU.widen (head (x::xs)) = 131 ↔ x = .keyword .nextLoop := by
    rw [head_cons]; exact (Scan.byte_eq (v := keywordByte .nextLoop)).trans (tag_keyword ok)
  simp only [firstTests,Test.select,Test.Case.holds,beq_iff_eq,nz,f,e,ite_false]

private theorem listSelect (ok : Store.CodeOK (x :: xs)) :
    Test.select pc%L.findNext_80 (CPU.widen (head (x::xs))) listTests =
      if x == .char ',' then pc%L.foundNext
      else if stopList x then pc%L.resetList else pc%L.findNext_80 := by
  have eq (b : UInt8) (l : 32 ≤ b.toNat) (u : b.toNat ≤ 126) :
      CPU.widen (head (x::xs)) = CPU.widen b ↔ x = .char (Char.ofNat b.toNat) := by
    rw [head_cons]; exact Scan.byte_eq.trans (tag_char ok l u)
  have a : CPU.widen (head (x::xs)) = 58 ↔ x = .char ':' := eq 58 (by decide) (by decide)
  have b : CPU.widen (head (x::xs)) = 34 ↔ x = .char '"' := eq 34 (by decide) (by decide)
  have c : CPU.widen (head (x::xs)) = 39 ↔ x = .char '\'' := eq 39 (by decide) (by decide)
  have d : CPU.widen (head (x::xs)) = 143 ↔ x = .keyword .rem := by
    rw [head_cons]; exact (Scan.byte_eq (v := keywordByte .rem)).trans (tag_keyword ok)
  have e : CPU.widen (head (x::xs)) = 132 ↔ x = .keyword .data := by
    rw [head_cons]; exact (Scan.byte_eq (v := keywordByte .data)).trans (tag_keyword ok)
  have f : CPU.widen (head (x::xs)) = 44 ↔ x = .char ',' := eq 44 (by decide) (by decide)
  simp only [listTests,Test.select,Test.Case.holds,beq_iff_eq,a,b,c,d,e,f,stopList,Bool.or_eq_true]
  by_cases comma : x = .char ','
  · subst x; decide
  simp only [comma,ite_false]
  grind

def flag (inList : Bool) : Word := if inList then 1 else 0

theorem classify (cur : Cursor stop (x::xs) m) (state : m.get .X5 = flag inList)
    (lo : budget+21 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.findNext m = exec g (choice x inList) t ∧
      Frame m t [] := by
  obtain ⟨l,rfl⟩ := splitGas gas 6
  obtain ⟨g,u,left,step,fu,cu⟩ := cur.tests firstChain l
  rw [firstSelect cur.ok] at step
  change exec (l+6) _ _ = _ at step
  rw [step,choice]
  by_cases nested : x = .keyword .forLoop
  · simp only [beq_iff_eq,nested,ite_true]; exact ⟨g,u,by omega,rfl,fu⟩
  by_cases next : x = .keyword .nextLoop
  · simp only [beq_iff_eq,next,ite_true,Bool.or_eq_true,true_or]
    exact ⟨g,u,by omega,rfl,fu⟩
  simp only [beq_iff_eq,nested,next,ite_false,Bool.or_eq_true,false_or]
  obtain ⟨k,rfl⟩ := splitGas g 2
  let a := compared u .X5 0
  have fa : Frame u a [] := Frame.refl.cmp
  execute_pc L.findNext_24 .. L.findNext_28
  cases inList with
  | false =>
    rw [ite_eq_left (by simp [compared_eq,fu.reg .X5 (by decide),state,flag])]
    simp only [Bool.false_and,Bool.false_eq_true,ite_false]
    exact ⟨k,a,by omega,rfl,fu.trans fa⟩
  | true =>
    rw [ite_eq_right (by simp [compared_eq,fu.reg .X5 (by decide),state,flag])]
    obtain ⟨r,rfl⟩ := splitGas k 12
    obtain ⟨q,t,low,run,ft,_⟩ := (cu.keep fa).tests listChain r
    rw [listSelect cur.ok] at run
    change exec (r+12) _ a = _ at run
    rw [run]
    have fr := (fu.trans fa).trans ft
    simp only [Bool.true_and,beq_iff_eq]
    split
    · exact ⟨q,t,by omega,rfl,fr⟩
    split
    · exact ⟨q,t,by omega,rfl,fr⟩
    obtain ⟨p,rfl⟩ := splitGas q 1
    exact ⟨p,t,by omega,more (step%L.findNext_80 _),fr⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Loop.Search
