import GWBasic.Proofs.Text.LineInput.Closing

/-! The semicolon is mandatory after a quoted prompt. Spaces on either side leave the prompt pointer and the statement boundary unchanged. -/

namespace GWBasic.Proofs.Text.LineInput

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
open Interactive.Entry (Writes get_write read_put)
open Expression.Temps (At)
variable {line : List UInt8} {flag : UInt8} {v : CPU.State} {y : MachineState}
open ImageIndex (code poll linked)
open Expression.Symbols
open Interactive.Entry.Flow (packed head size splitArgs split_spaces space_free)
open Expression (args rest budget)
open Evaluation (Focus)
open Spec.Session (perform lift)
open Spec (Symbol Binding)
open Interactive.Entry.Store.Extended (CodeOK)
variable {sym : Symbol} {ix : List Nat} {row : Binding} {pos addr : Nat} {prompt : String}
open Entry.Flow.Assignment (regs)
open Entry (byte_widen)
open Entry.Flow.Stack (savedBytes)
open Entry.Flow renaming address → positionOf
open Answer (Resumed Parked)
open Entry.Flow.Stack.Extended (region saveCursor)
open Control.Stack (siteOf siteBounds buffer origin updateOrigin Kept)
open Entry (encoded output_match)
open Expression (Caller)
open Evaluation (focus)
open Statement (normalized handler body Command)
open Record (unpack)
variable {raw tail zs : Code}
open Expression.Literal (quote Span charBytes)
open Expression (trimmed sameRest)
open Expression.Temps (skipCost)
open Evaluation (bound skipBound skipNext)
open Entry.Flow (begins)
variable {cs : List Char} {closed : Bool}
open Expression (PointerAt)
open Expression.Literal (ending)
open Interactive.Entry.Store (printable_byte)
open Control.Path (nextRegs)


verify_text L.lineSuffix .. L.lineSuffix_12

theorem semicolon (inc : Includes P) (h : Focus w env shadow r loc lines last 0 xs textpc%L.lineSuffix_4 s m)
    (msg : Prompt r last (s.get .X2) prompt) (enough : 131510000 ≤ gas) :
    Matches (Related P) (suffix w env pending loc lines prompt xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,b,fr,ha,ea⟩ := h.require 59 textpc%L.lineSuffix_12 (textstep%L.lineSuffix_4 _)
    (fun s => textstep%L.lineSuffix_8 s) k
  rw [ea]
  by_cases test : head xs = 59
  · rw [ite_eq_left test] at ha
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ';' :: ts := Control.Path.symbol h.input.toTail.toTokens test
    obtain ⟨input,used,headEq⟩ := h.input.punct (by decide)
    have cost := skipNext h.input.toTail
    obtain ⟨g,rfl⟩ := splitGas k (skipCost ts)
    obtain ⟨t,u,ft,last',eu⟩ := ha.advance input used (dst:=textpc%L.lineTarget) (textstep%L.lineSuffix_12 _) g
    have ptr : t.get .X2 = s.get .X2 := (ft.reg _ (by decide)).trans (fr.reg _ (by decide))
    rw [←ptr] at msg
    have eq := lookup (pending:=pending) (gas:=g) inc last' msg (by have := bound input;omega)
    rw [resolve,trimmed h.input.toTail.toTokens.tail] at eq
    rw [eu,suffix,headEq,←used.next]
    exact eq
  · rw [ite_eq_right test] at ha
    have no : ¬∃ ts, args xs = .char ';' :: ts := mt (h.input.toTail.toTokens.begins 59).mpr test
    rw [suffix]
    split
    · exact False.elim (no ⟨_,by assumption⟩)
    exact ha.active.fail Control.Repair.correction .syntaxError pending (by omega)

theorem afterQuote (inc : Includes P) (span : Span cs true ys)
    (h : Focus w env shadow r loc lines last 0 (quote :: Expression.Literal.text cs true ys) textpc%L.promptByte s m)
    (ptr : s.get .X2 = s.get .X4) (active : At 0 textpc%L.lineSuffix t u)
    (fr : Frame s t scanRegs) (high : CPU.PreservesUpper m.data u.data)
    (here : PointerAt last (packed (ending true ys)) t) (enough : 131520000 ≤ gas) :
    Matches (Related P) (suffix w env pending loc lines (String.ofList cs) (spaces ys))
      (Console.cycle .terminal gas (.running none u)) := by
  have tokens := Expression.Literal.tailTokens h.input.toTail.toTokens
  have cur : Cursor last (34::packed ys) t :=
    ⟨here.fits,here.size,here.data,here.ptr,(fr.reg _ (by decide)).trans h.cursor.head⟩
  have cost : skipCost ys ≤ 6382 := by
    apply Evaluation.skipLimit (r:=r)
    refine List.IsSuffix.trans ?_ h.input.suffix
    exact ⟨quote :: cs.map Token.char ++ [quote],by simp [Expression.Literal.text,ending]⟩
  obtain ⟨g,rfl⟩ := splitGas gas (skipCost ys)
  obtain ⟨v,a,fv,ha,cursor,ka,ea⟩ := active.next tokens cur (dst:=textpc%L.lineSuffix_4) (textstep%L.lineSuffix _) g
  have frame : Frame s v (.X0::nextRegs) := (fr.weaken (by decide)).trans (fv.weaken (by decide))
  have input := span.input h.input
  have next : Focus w env shadow r loc lines last 0 (spaces ys) textpc%L.lineSuffix_4 v a :=
    ⟨h.ok,input,h.source.keep frame,h.active.keep frame (h.active.toLive.move frame ha.rep (high.trans ka)),
      cursor,ha.area.count,by simpa using input.length⟩
  have msg : Prompt r last (v.get .X2) (String.ofList cs) := by
    rw [frame.reg _ (by decide),ptr,h.cursor.ptr]
    obtain ⟨eq,clear⟩ := encodedPrompt span
    exact .quoted (tail:=packed ys) h.input.suffix
      (by rw [eq];exact Expression.Literal.packedText cs true ys) (by rwa [eq])
  rw [ea]
  exact semicolon inc next msg (by omega)

end GWBasic.Proofs.Text.LineInput
