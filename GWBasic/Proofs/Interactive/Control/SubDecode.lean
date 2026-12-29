import GWBasic.Proofs.Interactive.Control.SkipToken
import GWBasic.Proofs.Interactive.Control.Stack

namespace GWBasic.Proofs.Interactive.Entry.Flow.Subroutine

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token)

variable {m : CPU.State} {stop : Nat} {xs : Code} {x : Token}

verify_pc L.subSuffix .. L.subFieldString_16

open ContextMode

def scanPC : ContextMode → Int64
  | .code => pc%L.subSuffix
  | .quoted => pc%L.subString
  | .fields => pc%L.subFields
  | .fieldString => pc%L.subFieldString
  | .remark => pc%L.subComment

def skipPC : ContextMode → Int64
  | .code => pc%L.subSkip
  | .quoted => pc%L.subQuote
  | .fields => pc%L.subData
  | .fieldString => pc%L.subFieldQuote
  | .remark => pc%L.subRemark

private def fallback : ContextMode → Int64
  | .code => pc%L.subSkip
  | .quoted => pc%L.subString_16
  | .fields => pc%L.subFields_24
  | .fieldString => pc%L.subFieldString_16
  | .remark => pc%L.subComment_8

private def choices : ContextMode → List Test.Case
  | .code => [⟨.eq,0,pc%L.saveSub⟩,⟨.eq,58,pc%L.saveSub⟩,⟨.eq,39,pc%L.saveSub⟩,
      ⟨.eq,34,pc%L.subQuote⟩,⟨.eq,143,pc%L.subRemark⟩,⟨.eq,132,pc%L.subData⟩]
  | .quoted => [⟨.eq,0,pc%L.saveSub⟩,⟨.eq,34,pc%L.subSkip⟩]
  | .fields => [⟨.eq,0,pc%L.saveSub⟩,⟨.eq,58,pc%L.saveSub⟩,⟨.eq,34,pc%L.subFieldQuote⟩]
  | .fieldString => [⟨.eq,0,pc%L.saveSub⟩,⟨.eq,34,pc%L.subData⟩]
  | .remark => [⟨.eq,0,pc%L.saveSub⟩]

private theorem chain (q : ContextMode) :
    Test.Chain .X1 (fallback q) (scanPC q) (choices q) := by
  cases q with
  | code => rw [scanPC]; test_chain L.subSuffix to L.subSkip
  | quoted => rw [scanPC]; test_chain L.subString to L.subString_16
  | fields => rw [scanPC]; test_chain L.subFields to L.subFields_24
  | fieldString => rw [scanPC]; test_chain L.subFieldString to L.subFieldString_16
  | remark => rw [scanPC]; test_chain L.subComment to L.subComment_8

def nextPC (q : ContextMode) (b : UInt8) :=
  if b = 0 then pc%L.saveSub else
  match q with
  | .code =>
    if b = 58 then pc%L.saveSub else if b = 39 then pc%L.saveSub else
    if b = 34 then skipPC .quoted else if b = 143 then skipPC .remark else
    if b = 132 then skipPC .fields else skipPC .code
  | .quoted => if b = 34 then skipPC .code else skipPC .quoted
  | .fields =>
    if b = 58 then pc%L.saveSub else if b = 34 then skipPC .fieldString else skipPC .fields
  | .fieldString => if b = 34 then skipPC .fields else skipPC .fieldString
  | .remark => skipPC .remark

private def selected (q : ContextMode) (b : UInt8) :=
  Test.select (fallback q) (CPU.widen b) (choices q)

private theorem decoded (q : ContextMode) : ∀ b : UInt8,
    selected q b = nextPC q b ∨
    (selected q b = fallback q ∧ nextPC q b = skipPC q) := by
  cases q <;> decide +kernel

private theorem fall (q : ContextMode) (gas : Nat) (m : CPU.State) :
    ∃ g, gas ≤ g ∧ exec (gas+1) (fallback q) m = exec g (skipPC q) m := by
  cases q with
  | code => exact ⟨_,Nat.le_succ _,rfl⟩
  | quoted => exact ⟨_,Nat.le_refl _,more (step%L.subString_16 _)⟩
  | fields => exact ⟨_,Nat.le_refl _,more (step%L.subFields_24 _)⟩
  | fieldString => exact ⟨_,Nat.le_refl _,more (step%L.subFieldString_16 _)⟩
  | remark => exact ⟨_,Nat.le_refl _,more (step%L.subComment_8 _)⟩

theorem decode (q : ContextMode) (cur : Cursor stop xs m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+13) (scanPC q) m = exec g (nextPC q (head xs)) t ∧
      Frame m t [] ∧ Cursor stop xs t := by
  have bound : (choices q).length ≤ 6 := by cases q <;> decide
  obtain ⟨j,eq⟩ : ∃ j, gas+13 = j+1+(choices q).length*2 :=
    ⟨12+gas-(choices q).length*2,by omega⟩
  obtain ⟨k,t,lo,run,fr,next⟩ := cur.tests (chain q) (j+1)
  rw [eq,run]
  change ∃ g u, gas ≤ g ∧ exec k (selected q (head xs)) t = _ ∧ _
  rcases decoded q (head xs) with same | ⟨toFall,toSkip⟩
  · rw [same]
    exact ⟨k,t,by omega,rfl,fr,next⟩
  · obtain ⟨l,rfl⟩ := splitGas k 1
    obtain ⟨g,left,step⟩ := fall q l t
    rw [toFall,toSkip,step]
    exact ⟨g,t,by omega,rfl,fr,next⟩

theorem skip (q : ContextMode) (cur : Cursor stop (x :: xs) m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+13) (skipPC q) m =
      exec g (scanPC q) t ∧ Frame m t [.X30,.X4,.X27,.X1] ∧ Cursor stop xs t := by
  cases q with
  | code =>
    obtain ⟨j,t,lo,step,fr,next⟩ := skipToken cur pc%L.subSkip_4 (gas+1)
    obtain ⟨g,rfl⟩ := splitGas j 1
    rw [skipPC,more (step%L.subSkip _)]
    exact ⟨g,t,by omega,step.trans (more (step%L.subSkip_4 _)),fr,next⟩
  | quoted =>
    rw [skipPC,more (step%L.subQuote _)]
    obtain ⟨g,t,lo,step,fr,next⟩ := skipToken cur pc%L.subString (gas+1)
    exact ⟨g,t,by omega,step,fr,next⟩
  | fields =>
    rw [skipPC,more (step%L.subData _)]
    obtain ⟨g,t,lo,step,fr,next⟩ := skipToken cur pc%L.subFields (gas+1)
    exact ⟨g,t,by omega,step,fr,next⟩
  | fieldString =>
    rw [skipPC,more (step%L.subFieldQuote _)]
    obtain ⟨g,t,lo,step,fr,next⟩ := skipToken cur pc%L.subFieldString (gas+1)
    exact ⟨g,t,by omega,step,fr,next⟩
  | remark =>
    rw [skipPC,more (step%L.subRemark _)]
    obtain ⟨g,t,lo,step,fr,next⟩ := skipToken cur pc%L.subComment (gas+1)
    exact ⟨g,t,by omega,step,fr,next⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Subroutine
