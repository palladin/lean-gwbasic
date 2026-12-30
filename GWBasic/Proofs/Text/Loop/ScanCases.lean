import GWBasic.Proofs.Text.Loop.ScanList

/-! Decode the test chains in findNext. Markers for extended text keywords cannot be confused with FOR, NEXT, REM or DATA. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Live SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base count tagOf Parameters word)
open Entry.Store.Extended (CodeOK)
open Statement (Cursor Fragment delimiter)
open Expression (Input)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code Token spaces Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8}
  {fs : List Spec.Frame} {c : Counter} {P : Invariant}
open Entry (Writes)
open Entry.Flow.Loop (Data At arguments room span markRegs)
open Entry.Flow.Loop renaming counter → makeCounter
open Control.Stack (siteOf)
open Spec (Header)
open Expression (Path extendStep)
variable {p exit : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending}
open Control.Stack (Loose Plain alignedShape)
open Screen (Aligned)
open Spec (scanNext findNext)
open Entry.Flow (space_free)
variable {x : Token} {list : Bool} {depth : Nat}
open Entry.Flow.Loop.Search (stopList flag)
open Entry.Store.Extended (tag tag_ok)
open Entry.Test (Case Checks)
open Entry.Scan (byte_eq)


verify_text L.scanLoop .. L.resetList_4
verify_text L.foundNext .. L.foundNext_16
verify_text L.matchingNext .. L.matchingNext

def firstTests : List Case :=
  [⟨.eq,0,textpc%L.scanLoopLine⟩,⟨.eq,130,textpc%L.nestedFor⟩,⟨.eq,131,textpc%L.foundNext⟩]

def listTests : List Case :=
  [⟨.eq,58,textpc%L.resetList⟩,⟨.eq,34,textpc%L.resetList⟩,⟨.eq,39,textpc%L.resetList⟩,
   ⟨.eq,143,textpc%L.resetList⟩,⟨.eq,132,textpc%L.resetList⟩,⟨.eq,44,textpc%L.foundNext⟩]

theorem firstChain : Checks exec .X1 textpc%L.findNext_24 textpc%L.findNext firstTests := by
  text_chain L.findNext to L.findNext_24

theorem listChain : Checks exec .X1 textpc%L.findNext_80 textpc%L.findNext_32 listTests := by
  text_chain L.findNext_32 to L.findNext_80

theorem firstSelect (a : Tokens (x::xs)) :
    Entry.Test.select textpc%L.findNext_24 (CPU.widen (head (x::xs))) firstTests =
      if x == .keyword .forLoop then textpc%L.nestedFor
      else if x == .keyword .nextLoop then textpc%L.foundNext else textpc%L.findNext_24 := by
  have nz : CPU.widen (head (x::xs)) ≠ 0 := mt (byte_eq (v:=0)).mp
    (by rw [Entry.Flow.head_cons];exact (tag_ok a.ok).1)
  have f : CPU.widen (head (x::xs)) = 130 ↔ x = .keyword .forLoop := by
    rw [Entry.Flow.head_cons];exact (byte_eq (v:=keywordByte .forLoop)).trans (Conditional.tagKeyword a)
  have e : CPU.widen (head (x::xs)) = 131 ↔ x = .keyword .nextLoop := by
    rw [Entry.Flow.head_cons];exact (byte_eq (v:=keywordByte .nextLoop)).trans (Conditional.tagKeyword a)
  simp only [firstTests,Entry.Test.select,Case.holds,beq_iff_eq,nz,f,e,ite_false]

theorem listSelect (a : Tokens (x::xs)) :
    Entry.Test.select textpc%L.findNext_80 (CPU.widen (head (x::xs))) listTests =
      if x == .char ',' then textpc%L.foundNext
      else if stopList x then textpc%L.resetList else textpc%L.findNext_80 := by
  have eq (b : UInt8) (l : 32 ≤ b.toNat) (u : b.toNat ≤ 126) :
      CPU.widen (head (x::xs)) = CPU.widen b ↔ x = .char (Char.ofNat b.toNat) := by
    rw [byte_eq]
    constructor
    · intro h
      obtain ⟨_,eq⟩ := Control.Path.symbol a h l u
      exact (List.cons.inj eq).1
    rintro rfl
    rw [Entry.Flow.head_cons]
    change (Char.ofNat b.toNat).toNat.toUInt8 = b
    rw [Entry.Reader.char_code];simp
  have col : CPU.widen (head (x::xs)) = 58 ↔ x = .char ':' := eq 58 (by decide) (by decide)
  have qt : CPU.widen (head (x::xs)) = 34 ↔ x = .char '"' := eq 34 (by decide) (by decide)
  have apo : CPU.widen (head (x::xs)) = 39 ↔ x = .char '\'' := eq 39 (by decide) (by decide)
  have rem : CPU.widen (head (x::xs)) = 143 ↔ x = .keyword .rem := by
    rw [Entry.Flow.head_cons];exact (byte_eq (v:=keywordByte .rem)).trans (Conditional.tagKeyword a)
  have dat : CPU.widen (head (x::xs)) = 132 ↔ x = .keyword .data := by
    rw [Entry.Flow.head_cons];exact (byte_eq (v:=keywordByte .data)).trans (Conditional.tagKeyword a)
  have comma : CPU.widen (head (x::xs)) = 44 ↔ x = .char ',' := eq 44 (by decide) (by decide)
  simp only [listTests,Entry.Test.select,Case.holds,beq_iff_eq,col,qt,apo,rem,dat,comma,stopList,Bool.or_eq_true]
  by_cases yes : x = .char ','
  · subst x;decide
  simp only [yes,ite_false]
  grind

end GWBasic.Proofs.Text.Loop
