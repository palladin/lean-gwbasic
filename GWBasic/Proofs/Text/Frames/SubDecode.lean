import GWBasic.Proofs.Text.Frames.Skip
import GWBasic.Proofs.Text.Frames.Available

/-! Verify all byte tests for the five modes used when looking for a return address. -/

namespace GWBasic.Proofs.Text.Control.Stack

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas encoded read_put compared compared_ge leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}

open Interactive.Entry (Writes)
open Interactive.Entry.Flow.Stack (base count word savedBytes Retains)
open Control.Path (exec more)
open Statement (Rest)
variable {fs : List Spec.Frame} {i j n a cost : Nat} {b : UInt8} {bs : List UInt8}
  {rs : List XReg} {p : Spec.Cursor} {r : Fragment} {v : CPU.State}
variable {f : Spec.Frame} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (mode)
open Interactive.Entry.Flow renaming address → positionOf
variable {row : Nat}
open Spec (Token)
open Interactive.Entry (get_compared)
open Interactive.Entry.Flow (head_cons Shape ContextMode)
open Interactive.Entry.Store.Extended (width tag tag_ok)
open Expression (extendStep)
open Expression renaming Path → Steps
variable {x : Token} {q : ContextMode} {c : Char}

verify_text L.subSuffix .. L.subFieldString_16

def scanPC : ContextMode → Int64
  | .code => textpc%L.subSuffix
  | .quoted => textpc%L.subString
  | .fields => textpc%L.subFields
  | .fieldString => textpc%L.subFieldString
  | .remark => textpc%L.subComment

def skipPC : ContextMode → Int64
  | .code => textpc%L.subSkip
  | .quoted => textpc%L.subQuote
  | .fields => textpc%L.subData
  | .fieldString => textpc%L.subFieldQuote
  | .remark => textpc%L.subRemark

private def fallback : ContextMode → Int64
  | .code => textpc%L.subSkip
  | .quoted => textpc%L.subString_16
  | .fields => textpc%L.subFields_24
  | .fieldString => textpc%L.subFieldString_16
  | .remark => textpc%L.subComment_8

private def choices : ContextMode → List Interactive.Entry.Test.Case
  | .code => [⟨.eq,0,textpc%L.saveSub⟩,⟨.eq,58,textpc%L.saveSub⟩,⟨.eq,39,textpc%L.saveSub⟩,
      ⟨.eq,34,textpc%L.subQuote⟩,⟨.eq,143,textpc%L.subRemark⟩,⟨.eq,132,textpc%L.subData⟩]
  | .quoted => [⟨.eq,0,textpc%L.saveSub⟩,⟨.eq,34,textpc%L.subSkip⟩]
  | .fields => [⟨.eq,0,textpc%L.saveSub⟩,⟨.eq,58,textpc%L.saveSub⟩,⟨.eq,34,textpc%L.subFieldQuote⟩]
  | .fieldString => [⟨.eq,0,textpc%L.saveSub⟩,⟨.eq,34,textpc%L.subData⟩]
  | .remark => [⟨.eq,0,textpc%L.saveSub⟩]

private theorem chain (q : ContextMode) :
    Interactive.Entry.Test.Checks exec .X1 (fallback q) (scanPC q) (choices q) := by
  cases q with
  | code => rw [scanPC]; text_chain L.subSuffix to L.subSkip
  | quoted => rw [scanPC]; text_chain L.subString to L.subString_16
  | fields => rw [scanPC]; text_chain L.subFields to L.subFields_24
  | fieldString => rw [scanPC]; text_chain L.subFieldString to L.subFieldString_16
  | remark => rw [scanPC]; text_chain L.subComment to L.subComment_8

def nextPC (q : ContextMode) (b : UInt8) :=
  if b = 0 then textpc%L.saveSub else
  match q with
  | .code =>
    if b = 58 then textpc%L.saveSub else if b = 39 then textpc%L.saveSub else
    if b = 34 then skipPC .quoted else if b = 143 then skipPC .remark else
    if b = 132 then skipPC .fields else skipPC .code
  | .quoted => if b = 34 then skipPC .code else skipPC .quoted
  | .fields =>
    if b = 58 then textpc%L.saveSub else if b = 34 then skipPC .fieldString else skipPC .fields
  | .fieldString => if b = 34 then skipPC .fields else skipPC .fieldString
  | .remark => skipPC .remark

private def selected (q : ContextMode) (b : UInt8) :=
  Interactive.Entry.Test.select (fallback q) (CPU.widen b) (choices q)

private theorem decoded (q : ContextMode) : ∀ b : UInt8,
    selected q b = nextPC q b ∨
    (selected q b = fallback q ∧ nextPC q b = skipPC q) := by
  cases q <;> decide +kernel

private theorem fall (q : ContextMode) (s : CPU.State) :
    Steps 1 (fallback q) s (skipPC q) s := by
  cases q with
  | code => exact .refl
  | quoted => exact .step (textstep%L.subString_16 _)
  | fields => exact .step (textstep%L.subFields_24 _)
  | fieldString => exact .step (textstep%L.subFieldString_16 _)
  | remark => exact .step (textstep%L.subComment_8 _)

theorem decode (q : ContextMode) (cur : Cursor stop (packed xs) s) :
    ∃ t, Steps 13 (scanPC q) s (nextPC q (head xs)) t ∧
      Frame s t [] ∧ Cursor stop (packed xs) t := by
  have bound : (choices q).length ≤ 6 := by cases q <;> decide
  obtain ⟨t,fr,path⟩ := Expression.Path.test (chain q) s
  rw [cur.head] at path
  change Steps _ _ _ (selected q (head xs)) _ at path
  refine ⟨t,?_,fr,cur.keep fr⟩
  rcases decoded q (head xs) with same | ⟨toFall,toSkip⟩
  · rw [same] at path;exact path.extend (by omega)
  · rw [toFall] at path
    rw [toSkip]
    exact (path.add (fall q t)).extend (by omega)

theorem skip (q : ContextMode) (ok : CodeOK (x::xs)) (cur : Cursor stop (packed (x::xs)) s) :
    ∃ t, Steps 13 (skipPC q) s (scanPC q) t ∧ Frame s t scanRegs ∧ Cursor stop (packed xs) t := by
  cases q with
  | code =>
    obtain ⟨t,p,fr,next⟩ := skipToken ok cur textpc%L.subSkip_4
    exact ⟨t,((Expression.Path.step (textstep%L.subSkip s)).add p).add
      (.step (textstep%L.subSkip_4 t)),fr,next⟩
  | quoted =>
    obtain ⟨t,p,fr,next⟩ := skipToken ok cur textpc%L.subString
    exact ⟨t,((Expression.Path.step (textstep%L.subQuote s)).add p).extend (by decide),fr,next⟩
  | fields =>
    obtain ⟨t,p,fr,next⟩ := skipToken ok cur textpc%L.subFields
    exact ⟨t,((Expression.Path.step (textstep%L.subData s)).add p).extend (by decide),fr,next⟩
  | fieldString =>
    obtain ⟨t,p,fr,next⟩ := skipToken ok cur textpc%L.subFieldString
    exact ⟨t,((Expression.Path.step (textstep%L.subFieldQuote s)).add p).extend (by decide),fr,next⟩
  | remark =>
    obtain ⟨t,p,fr,next⟩ := skipToken ok cur textpc%L.subComment
    exact ⟨t,((Expression.Path.step (textstep%L.subRemark s)).add p).extend (by decide),fr,next⟩

end GWBasic.Proofs.Text.Control.Stack
