import GWBasic.Proofs.Text.NumericInput.Suffix

/-! Pass the quoted prompt and the cursor immediately after the quote to the punctuation check. An unterminated prompt has no observable output before the error. -/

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

theorem closing (inc : Includes P) (h : Active w env shadow loc lines textpc%L.promptSuffix s m)
    (saved : Checkpoint w shadow r loc lines last xs s) (msg : Quoted s prompt)
    (input : Input r (spaces ys)) (a : Tokens ys) (cost : Expression.Temps.skipCost ys ≤ 6382)
    (ptr : s.get .X5 = .ofNat 64 (last - (34 :: packed ys).length))
    (cur : Cursor last (34 :: (charBytes cs ++ 34 :: packed ys)) s)
    (parsedEq : parsed loc lines xs = separator prompt loc lines (spaces ys))
    (enough : 2113000 ≤ gas) :
    Matches (Related P) (response env w pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 1
  have f : Frame s (s.put .X4 (s.get .X5)) [.X4] := Frame.refl.put (by decide)
  obtain ⟨b,hb,_,eb⟩ := h.advance f (textstep%L.promptSuffix _) k
  have len := cur.size
  rw [List.length_cons,List.length_append] at len
  have endCur : Cursor last (34 :: packed ys) (s.put .X4 (s.get .X5)) := by
    refine ⟨cur.fits,by omega,?_,by rw [get_put,ite_eq_left rfl,ptr],(f.reg _ (by decide)).trans cur.head⟩
    have mem := cur.next.data
    rw [List.append_assoc] at mem
    have tail := (bytesAt.append.mp mem).2
    rw [List.length_append,show last - ((charBytes cs).length + (34 :: packed ys).length) +
      (charBytes cs).length = last - (34 :: packed ys).length by omega] at tail
    exact tail.same rfl
  unfold Expression.Temps.skipCost at cost
  obtain ⟨g,t,u,left,active,fr,atSuffix,run⟩ := Control.Path.callNext hb endCur
    (dst:=textpc%L.promptSuffix_8) (textstep%L.promptSuffix_4 _)
    (by omega : 2106387+7+leading (packed ys)*5 ≤ k)
  rw [a.bytes] at atSuffix
  rw [eb,run]
  exact suffix inc active (saved.same (fr.mem.trans f.mem)) ((msg.keep f).keep fr) input atSuffix parsedEq left

theorem quotePrompt (inc : Includes P) (h : Active w env shadow loc lines textpc%L.inputCmd_32 s m)
    (saved : Checkpoint w shadow r loc lines last xs s)
    (input : Input r (quote :: ys)) (cur : Cursor last (packed (quote :: ys)) s)
    (parsedEq : parsed loc lines xs = clause loc lines (quote :: ys))
    (enough : 2120000 ≤ gas) :
    Matches (Related P) (response env w pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨cs,closed,zs,span,rfl⟩ := Expression.Literal.span input.aligned
  have a := Expression.Literal.tailTokens input.toTail.toTokens
  have bound := input.length
  rw [span.length] at bound
  obtain ⟨addr,site,_⟩ := saved.atSite
  obtain ⟨lo,_,_⟩ := Control.Stack.buffer (env:=env) h.toLive site input.suffix
  rw [Expression.Literal.packedText] at cur lo
  obtain ⟨t,fr,msg,ptr,k,len,path⟩ := locate span cur lo
  obtain ⟨g,rfl⟩ := splitGas gas k
  obtain ⟨u,last',eq⟩ := Control.Path.reach h fr (path 0) g
  rw [Nat.zero_add] at eq
  rw [eq]
  rw [quoted span a] at parsedEq
  cases closed with
  | false =>
    rw [response,parsedEq,ite_eq_right (by decide)]
    exact last'.syntaxError Control.Repair.correction pending (by omega)
  | true =>
    have cost : Expression.Temps.skipCost zs ≤ 6382 := by
      apply Evaluation.skipLimit (r:=r)
      refine List.IsSuffix.trans ?_ input.suffix
      exact ⟨quote :: cs.map Token.char ++ [quote],by simp [Expression.Literal.text,ending]⟩
    exact closing (cs:=cs) inc last' (saved.same fr.mem) msg (span.input input) a cost ptr
      (Control.Reference.keep cur fr) parsedEq (by omega)

end GWBasic.Proofs.Text.NumericInput
