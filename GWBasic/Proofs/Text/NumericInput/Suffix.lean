import GWBasic.Proofs.Text.NumericInput.Literal

/-! After a closing quote, the two punctuation marks select different prompt text. A rejected separator reaches the normal syntax handler. -/

namespace GWBasic.Proofs.Text.NumericInput

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineState XReg)
open ImageIndex (opcode codeSize)
open Entry.Flow.Input (Intact Keeps Filtering normalized normalLine noSpaces)
open Answer (Resumed Parked)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t v : CPU.State}
  {m u y : MachineState} {pc dst : Int64} {gas n i j reserve : Nat}
  {line bs : List UInt8}
open Entry.Flow (packed size head splitArgs)
open Entry.Flow.Stack (savedBytes word)
open Entry.Flow renaming address → positionOf
open Control (SourceAt Tokens Tail)
open Spec (Code Token spaces Request)
open Statement (Fragment Cursor)
open Expression (Input args rest)
open Entry.Store.Extended (CodeOK)
open Spec.Session (lift)
open Entry (encoded output_match)
variable {xs ys zs : Code} {req : Request} {r : Fragment} {loc : Option Nat}
  {lines : List Spec.Line} {last : Nat} {P : Invariant} {pending : Spec.Pending}
open Entry.Flow.Assignment (name)
open Entry.Flow (space_free)
open Entry (leading)
open Defaults (alpha)
open Statement (delimiter)
variable {i' : Fin 26} {kind : Spec.NumericType} {prompt : String}
open Entry.Flow.Input (Prompt)
open Expression.Literal (quote Span charBytes ending)
open Expression (trimmed sameRest PointerAt)
open Entry.Flow (begins)
variable {cs : List Char} {closed : Bool}
open Expression (Path extendStep)
open Entry (compared compared_eq get_compared read_put)
open Control.Path (exec more)

verify_text L.promptSuffix .. L.promptNext

private def tests : List Entry.Test.Case := [⟨.eq,59,textpc%L.promptNext⟩,⟨.ne,44,textpc%L.syntax⟩]

private theorem markChecks : Entry.Test.Checks exec .X1 textpc%L.promptNext textpc%L.promptSuffix_12 tests := by
  text_chain L.promptSuffix_12 to L.promptNext

private theorem target : ∀ b : UInt8, Entry.Test.select textpc%L.promptNext (CPU.widen b) tests =
    if b = 59 ∨ b = 44 then textpc%L.promptNext else textpc%L.syntax := by decide +kernel

theorem afterSeparator (inc : Includes P) (h : Active w env shadow loc lines textpc%L.promptNext s m)
    (saved : Checkpoint w shadow r loc lines last xs s) (msg : Quoted s prompt)
    (q : Bool) (input : Input r (.char (Char.ofNat (marker q).toNat) :: ys))
    (cur : Cursor last (packed (.char (Char.ofNat (marker q).toNat) :: ys)) s)
    (parsedEq : parsed loc lines xs =
      separator prompt loc lines (.char (Char.ofNat (marker q).toNat) :: ys))
    (ch : s.get .X6 = CPU.widen (marker q)) (enough : 2106382 ≤ gas) :
    Matches (Related P) (response env w pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨after',eq⟩ := afterMark (prompt:=prompt) (loc:=loc) (lines:=lines) q input
  have cost := Evaluation.skipNext input.toTail
  unfold Expression.Temps.skipCost at cost
  obtain ⟨g,t,u,left,active,fr,ptr,run⟩ := Control.Path.callNext h
    (b:=(Char.ofNat (marker q).toNat).toNat.toUInt8) (bs:=packed ys) cur (dst:=textpc%L.inputTargets)
    (textstep%L.promptNext _) (by omega : 2100000+7+leading (packed ys)*5 ≤ gas)
  rw [input.toTail.toTokens.tail.bytes] at ptr
  rw [run]
  exact targets inc active (saved.same fr.mem) after' ptr ((msg.asPrompt q ch).keep fr) (parsedEq.trans eq) left

theorem suffix (inc : Includes P) (h : Active w env shadow loc lines textpc%L.promptSuffix_8 s m)
    (saved : Checkpoint w shadow r loc lines last xs s)
    (msg : Quoted s prompt) (input : Input r ys) (cur : Cursor last (packed ys) s)
    (parsedEq : parsed loc lines xs = separator prompt loc lines ys)
    (enough : 2106387 ≤ gas) :
    Matches (Related P) (response env w pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 1
  have f : Frame s (s.put .X6 (s.get .X1)) [.X6] := Frame.refl.put (by decide)
  obtain ⟨a,ha,_,ea⟩ := h.advance f (textstep%L.promptSuffix_8 _) k
  obtain ⟨g,t,u,left,ft,ptr,last',run⟩ := Control.Path.test markChecks ha (Control.Reference.keep cur f)
    (gas:=k) (need:=2106382) (by change 2106382+4 ≤ k;omega)
  rw [target] at last'
  rw [ea,run]
  by_cases good : head ys = 59 ∨ head ys = 44
  · rw [ite_eq_left good] at last'
    obtain ⟨q,eq⟩ : ∃ q, head ys = marker q := good.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
    have ch : t.get .X6 = CPU.widen (marker q) := by
      rw [ft.reg _ (by decide),get_put,ite_eq_left rfl,cur.head,←eq];rfl
    obtain ⟨zs,rfl⟩ := Control.Path.symbol input.toTail.toTokens eq
      (by cases q <;> decide) (by cases q <;> decide)
    exact afterSeparator inc last' (saved.same (ft.mem.trans f.mem)) ((msg.keep f).keep ft) q
      input ptr parsedEq ch left
  · rw [ite_eq_right good] at last'
    have no : separator prompt loc lines ys = none := by
      unfold separator
      split
      · exact False.elim (good (.inl ((input.toTail.toTokens.begins 59).mpr ⟨_,by assumption⟩)))
      · exact False.elim (good (.inr ((input.toTail.toTokens.begins 44).mpr ⟨_,by assumption⟩)))
      · rfl
    rw [response,parsedEq,no]
    exact last'.syntaxError Control.Repair.correction pending (by omega)

end GWBasic.Proofs.Text.NumericInput
