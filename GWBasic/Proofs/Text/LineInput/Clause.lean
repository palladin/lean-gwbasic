import GWBasic.Proofs.Text.LineInput.Suffix

/-! Distinguish a missing prompt, a closed prompt and an unterminated prompt. The target lookup only runs after the complete prompt prefix has been validated. -/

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


verify_text L.lineCommand_16 .. L.lineCommand_28

theorem readQuote (inc : Includes P) (h : Focus w env shadow r loc lines last 0
    (quote :: xs) textpc%L.lineCommand_28 s m) (enough : 131530000 ≤ gas) :
    Matches (Related P) (clause w env pending loc lines (quote :: xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨cs,closed,ys,span,rfl⟩ := Expression.Literal.span h.input.aligned
  have tokens := Expression.Literal.tailTokens h.input.toTail.toTokens
  have len := h.input.length
  rw [span.length] at len
  obtain ⟨g,rfl⟩ := splitGas gas (5*cs.length+6)
  obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.lineCommand_28 _) (g+5*cs.length+5)
  let q := s.put .X2 (s.get .X4)
  have f : Frame s q [.X2] := Frame.refl.put (by decide)
  have before := h.move f ha ka
  have cur := before.cursor
  rw [Expression.Literal.packedText] at cur
  obtain ⟨v,b,fr,hb,here,kb,eb⟩ :=
    scanStep (b:=34) ha ⟨cur.fits,cur.size,cur.data,cur.ptr⟩ (g+5*cs.length+4)
  obtain ⟨k,t,u,left,ft,last',ptr,ku,eu⟩ := scan hb here span g
  have frame : Frame q t scanRegs := (fr.weaken (by decide)).trans ft
  rw [quoted span tokens,←Nat.add_assoc g (5*cs.length),ea,eb,eu]
  cases closed with
  | false =>
    obtain rfl := span.final rfl
    have active := before.active.keep frame (before.active.toLive.move frame last'.rep (kb.trans ku))
    exact active.fail Control.Repair.correction .syntaxError pending (by omega)
  | true =>
    exact afterQuote inc span before (by simp [q,get_put]) last' frame (kb.trans ku) ptr (by omega)

theorem readClause (inc : Includes P) (h : Focus w env shadow r loc lines last 0 xs textpc%L.lineCommand_16 s m)
    (enough : 131530003 ≤ gas) :
    Matches (Related P) (clause w env pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 3
  obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.lineCommand_16 _) (g+2)
  let q := s.put .X2 0
  have fr : Frame s q [.X2] := Frame.refl.put (by decide)
  obtain ⟨t,u,ft,last',eu⟩ := (h.move fr ha ka).test 34 textpc%L.lineCommand_28 textpc%L.lineTarget
    (textstep%L.lineCommand_20 _) (fun a => (textstep%L.lineCommand_24 a).trans (by cases a.equal <;> rfl)) g
  rw [ea,eu]
  by_cases test : head xs = 34
  · rw [ite_eq_left test] at last'
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char '"' :: ts := Control.Path.symbol h.input.toTail.toTokens test
    exact readQuote inc last' (by omega)
  · rw [ite_eq_right test] at last'
    have no : ¬∃ ts, args xs = quote :: ts := mt (h.input.toTail.toTokens.begins 34).mpr test
    have zero : t.get .X2 = 0 := by rw [ft.reg _ (by decide),get_put,ite_eq_left rfl]
    rw [plain no]
    exact lookup inc last' (by rw [zero];exact .none) (by have := bound h.input;omega)

end GWBasic.Proofs.Text.LineInput
