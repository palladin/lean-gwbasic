import GWBasic.Proofs.Text.NumericInput.Literal

namespace GWBasic.Proofs.Text.NumericInput

open Core AArch64 Interactive
open Control (Active Tokens Tail)
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineState)
open Entry.Flow (packed size head begins)
open Spec (Code Token spaces)
open Statement (Fragment Cursor)
open Expression (Input args Path)
open Entry (leading compared compared_eq get_compared)
open Entry.Flow.Input (Prompt)
open Expression.Literal (quote charBytes ending)
open Control.Path (exec more)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t v : CPU.State} {m u : MachineState}
  {dst : Int64} {gas j : Nat} {bs : List UInt8} {xs ys zs : Code} {r : Fragment} {loc : Option Nat}
  {lines : List Spec.Line} {last : Nat} {P : Invariant} {pending : Spec.Pending} {prompt : String}
  {cs : List Char} {closed : Bool}

/-! After a closing quote, the two punctuation marks select different prompt text. A rejected separator reaches the normal syntax handler. -/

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

/-! Pass the quoted prompt and the cursor immediately after the quote to the punctuation check. An unterminated prompt has no observable output before the error. -/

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

/-! The same entry proof covers an original INPUT command and a retry. The saved position precedes the optional prompt and all targets. -/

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
