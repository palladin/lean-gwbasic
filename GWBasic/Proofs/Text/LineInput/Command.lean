import GWBasic.Proofs.Text.LineInput.Closing
import GWBasic.Proofs.Text.Conditional.Choose
import GWBasic.Proofs.Text.Control.Marker
import GWBasic.Proofs.Text.Screen.KeySpec
import GWBasic.Proofs.Text.Statement.Handler

namespace GWBasic.Proofs.Text.LineInput

open Core AArch64 Interactive
open Control (Active SourceAt Tail Tokens)
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineState XReg)
open Spec (Code Token spaces Binding)
open Statement (Fragment Cursor normalized handler body Command)
open Expression (Input args rest trimmed PointerAt)
open Expression.Temps (Count At skipCost)
open ImageIndex (code)
open Expression.Symbols
open Interactive.Entry.Flow (packed head size splitArgs split_spaces space_free)
open Evaluation (Focus bound skipBound skipNext)
open Control.Stack (buffer)
open Record (unpack)
open Expression.Literal (quote Span ending)
open Entry.Flow (begins)
open Control.Path (nextRegs)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {dst : Int64} {loc : Option Nat} {lines : List Spec.Line} {gas j a last : Nat} {b : UInt8}
  {q : Word} {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending} {reg : XReg}
  {v : CPU.State} {row : Binding} {prompt : String} {tail : Code} {cs : List Char} {closed : Bool}

/-! The semicolon is mandatory after a quoted prompt. Spaces on either side leave the prompt pointer and the statement boundary unchanged. -/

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

/-! Distinguish a missing prompt, a closed prompt and an unterminated prompt. The target lookup only runs after the complete prompt prefix has been validated. -/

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

/-! The LINE marker requires the genuine INPUT token before either an optional prompt or a target. -/

verify_text L.lineCommand .. L.lineCommand_12

private theorem needInput (tokens : Tokens xs) (eq : args xs = .keyword .input :: ys) : head xs = 133 := by
  apply (tokens.symbol 133).mp
  rw [args,splitArgs] at eq
  cases h : unpack xs with
  | nil => rw [h] at eq;exact nomatch eq
  | cons t ts =>
    rw [h,Spec.Parser.splitStatement.split] at eq
    split at eq
    · exact nomatch eq
    split at eq
    · exact nomatch eq
    obtain rfl := (List.cons.inj eq).1
    rfl

theorem inputKeyword (inc : Includes P) (h : Focus w env shadow r loc lines last 0 xs textpc%L.lineCommand_4 s m)
    (enough : 131540000 ≤ gas) :
    Matches (Related P) (run w env pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 2
  obtain ⟨a,b,_,hb,eb⟩ := h.require 133 textpc%L.lineCommand_12 (textstep%L.lineCommand_4 _)
    (fun s => textstep%L.lineCommand_8 s) g
  rw [eb]
  have tokens := h.input.toTail.toTokens
  by_cases test : head xs = 133
  · rw [ite_eq_left test] at hb
    obtain ⟨ts,rfl⟩ := (Conditional.leadingKey (key:=.input) tokens).mp test
    have input := Conditional.afterKey h.input.suffix tokens
    have := skipNext h.input.toTail
    obtain ⟨k,rfl⟩ := splitGas g (skipCost ts)
    obtain ⟨t,u,last',eu⟩ := Focus.beginArgs h.ok input tokens.tail hb.source hb.active
      (b:=133) hb.cursor hb.counter (dst:=textpc%L.lineCommand_16) (textstep%L.lineCommand_12 _) k
    rw [clauseEq tokens.tail,eu]
    exact readClause inc last' (by omega)
  · rw [ite_eq_right test] at hb
    rw [run,Spec.Session.linePrompt]
    · exact hb.active.fail Control.Repair.correction .syntaxError pending (by omega)
    · exact fun _ eq => test (needInput tokens eq)

/-! The same LINE INPUT proof applies to commands typed at the prompt and commands read from a numbered program. -/

open Screen (mark)
open Entry.Flow (Shape)

theorem spec (cmd : Command w env) (start : normalized cmd.row = mark 163 :: xs)
    (a : Tokens xs) : cmd.spec = run w env cmd.pending cmd.loc cmd.following
      (spaces xs) := by
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body =
    Statement.spelling "LINE" ++ unpack xs at parsed
  have name := Statement.spelled (ds := "LINE".toList) (by decide)
    (Statement.identifier_edge start (by decide)).split
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  have split : Spec.Parser.splitStatement (Statement.spelling "LINE" ++ unpack xs) =
      (Statement.spelling "LINE" ++ (splitArgs (unpack xs)).1,(splitArgs (unpack xs)).2) := rfl
  rw [split,run,args,rest,←a.source,split_spaces]
  dsimp only
  change Spec.identifier (Statement.spelling "LINE" ++ (splitArgs (unpack xs)).1) =
    ("LINE",(splitArgs (unpack xs)).1) at name
  simp only [name]
  rfl

theorem command (inc : Includes P) (cmd : Command w env)
    (start : handler (body cmd.row) = .lineInput)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following textpc%L.lineCommand s m)
    (cur : Cursor last (body cmd.row) s) (scratch : Count m.data 0) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,first,tokens,aligned⟩ := Control.markerStart cmd.ok start 163
  rw [spec cmd first tokens]
  rw [Statement.physical cmd.ok,first] at cur
  have full := Tail.start cmd.ok
  rw [first] at full
  have shape : Shape .code (Statement.spelling "LINE" ++ unpack xs) := full.shape
  have tail : Tail cmd.row xs := full.drop shape.step.step.step.step
  have input : Input cmd.row (spaces xs) := ⟨tail.spaced,aligned.spaces,space_free _⟩
  have cost := skipBound tail
  unfold Statement.reserve at enough
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨t,u,h,eq⟩ := Focus.beginArgs cmd.ok input tokens src a (b:=163) cur scratch
    (dst:=textpc%L.lineCommand_4) (textstep%L.lineCommand _) j
  rw [eq]
  exact inputKeyword inc h (by omega)

theorem direct (inc : Includes P) (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .lineInput) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq (command inc)

theorem stored (inc : Includes P) (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .lineInput) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq (command inc)

end GWBasic.Proofs.Text.LineInput
