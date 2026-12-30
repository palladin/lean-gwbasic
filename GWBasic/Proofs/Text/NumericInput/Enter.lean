import GWBasic.Proofs.Text.NumericInput.Quote

/-! The same entry proof covers an original INPUT command and a retry. The saved position precedes the optional prompt and all targets. -/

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

verify_text L.inputCmd .. L.inputCmd_28

theorem readClause (inc : Includes P) (h : Active w env shadow loc lines textpc%L.inputCmd_12 s m)
    (ch : Checkpoint w shadow r loc lines last xs s) (input : Input r ys)
    (cur : Cursor last (packed ys) s) (parsedEq : parsed loc lines xs = clause loc lines ys)
    (enough : 2120005 ≤ gas) :
    Matches (Related P) (response env w pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  let t := compared (((s.put .X3 0).put .X5 0).put .X6 59) .X1 34
  have f : Frame s t [.X3,.X5,.X6] := by unfold t;keep_registers
  have test : (!t.equal) = true ↔ head ys ≠ 34 := by
    rw [show (!t.equal) = true ↔ ¬t.equal = true by cases t.equal <;> decide]
    apply not_congr
    simp only [t,compared_eq,get_put,reduceCtorEq,ite_false,cur.head,beq_iff_eq]
    exact Entry.Scan.byte_eq (v:=34)
  have path : exec 5 textpc%L.inputCmd_12 s =
      exec 0 (if head ys = 34 then textpc%L.inputCmd_32 else textpc%L.inputTargets) t := by
    rw [more (textstep%L.inputCmd_12 _),more (textstep%L.inputCmd_16 _),more (textstep%L.inputCmd_20 _),
      more (textstep%L.inputCmd_24 _),more (textstep%L.inputCmd_28 _)]
    simp only [←show t = compared (((s.put .X3 0).put .X5 0).put .X6 59) .X1 34 from rfl,test,ite_not]
  obtain ⟨g,rfl⟩ := splitGas gas 5
  obtain ⟨u,last',eq⟩ := Control.Path.reach h f path g
  have ptr := Control.Reference.keep cur f
  rw [eq]
  by_cases yes : head ys = 34
  · rw [ite_eq_left yes] at last'
    obtain ⟨ts,rfl⟩ := Control.Path.symbol input.toTail.toTokens yes
    exact quotePrompt inc last' (ch.same f.mem) input ptr parsedEq (by omega)
  · rw [ite_eq_right yes] at last'
    have msg : Prompt t "? " := by
      refine ⟨0,[],true,.inl rfl,by decide,bytesAt.nil,?_,?_,?_,rfl⟩ <;> simp [t,get_compared,get_put]
    have no : ¬begins quote (args ys) := mt (input.toTail.toTokens.begins 34).mpr yes
    exact targets inc last' (ch.same f.mem) input ptr msg (parsedEq.trans (plain no)) (by omega)

theorem enter (inc : Includes P) : Enter P := by
  intro w env shadow r loc lines last xs s m gas ok start src active cur enough pending
  have full := Tail.start ok
  rw [start] at full
  have input := Expression.keyword ok start
  obtain ⟨k,rfl⟩ := splitGas gas 29
  obtain ⟨g,t,u,left,a,_,_,atKeyword,site,_,saved⟩ := LineInput.saveAt active full.suffix src cur
    (dst:=textpc%L.inputCmd_8) (textstep%L.inputCmd _) (textstep%L.inputCmd_4 _) k
  have cost := Evaluation.skipNext full
  unfold Expression.Temps.skipCost at cost
  obtain ⟨j,b,c,le,ha,fr,ptr,run⟩ := Control.Path.callNext a (b:=133) (bs:=packed xs) atKeyword
    (dst:=textpc%L.inputCmd_12) (textstep%L.inputCmd_8 _) (by omega : 2120005+7+leading (packed xs)*5 ≤ g)
  rw [full.toTokens.tail.bytes] at ptr
  have ch : Checkpoint w shadow r loc lines last xs t := ⟨ok,start,site⟩
  rw [saved,run]
  exact readClause inc ha (ch.same fr.mem) input ptr rfl le

end GWBasic.Proofs.Text.NumericInput
