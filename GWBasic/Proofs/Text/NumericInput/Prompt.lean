import GWBasic.Proofs.Text.NumericInput.Targets
import GWBasic.Proofs.Text.NumericInput.Arrival
import GWBasic.Proofs.Interactive.Input.Emit
import GWBasic.Proofs.Interactive.Input.Saved

namespace GWBasic.Proofs.Text.NumericInput

open Core AArch64 Interactive
open Control (Active)
open Interactive.Entry (Frame splitGas)
open Kraken.AArch64 (MachineState)
open Entry.Flow (packed size head)
open Entry.Flow.Stack (word)
open Entry.Flow renaming address → positionOf
open Spec (Code spaces Request)
open Statement (Fragment Cursor delimiter)
open Expression (Input args rest)
open Spec.Session (lift)
open Entry (output_match leading)
open Defaults (alpha)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t v : CPU.State} {m u y : MachineState}
  {pc dst : Int64} {gas n i j reserve : Nat} {line bs : List UInt8} {xs ys : Code} {req : Request}
  {r : Fragment} {loc : Option Nat} {lines : List Spec.Line} {last : Nat} {P : Invariant}
  {pending : Spec.Pending} {kind : Spec.NumericType} {prompt : String}

/-! Check every target before displaying the prompt. The loop pays for each scalar once and each skipped space once, preserving the prompt and the saved request. -/

theorem check (h : Active w env shadow loc lines textpc%L.checkTarget s m)
    (input : Input r xs) (cur : Cursor last (packed xs) s)
    (n : Nat) (count : (args xs).length ≤ n)
    (enough : reserve+5+45*n+5*size xs ≤ gas) :
    ∃ g t u, reserve ≤ g ∧ Active w env shadow loc lines (targetPC n xs) t u ∧
      Frame s t Scalar.regs ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction n generalizing xs gas s m with
  | zero =>
    have empty : args xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have bad : ¬ alpha (head xs) := by
      have done := (Control.Path.empty input.toTail.toTokens).mp empty
      rcases done with eq|eq|eq <;> rw [eq] <;> decide
    exact Scalar.badName (dst:=textpc%L.checkTarget_4) h cur bad (textstep%L.checkTarget _) (by omega)
  | succ n ih =>
    by_cases valid : alpha (head xs)
    · obtain ⟨g,b,c,ys,i,kind,left,after,fr,ptr,read,_,_,one⟩ :=
        Scalar.call (dst:=textpc%L.checkTarget_4) h input cur valid (textstep%L.checkTarget _)
          (by omega : reserve+5+45*n+20+25+5*size xs ≤ gas)
      obtain ⟨k,t,u,le,ft,atNext,done,two⟩ := Control.Path.test checks after ptr
        (need:=reserve+5+45*n+12+5*size ys) (gas:=g) (by change reserve+5+45*n+12+5*size ys+8 ≤ g;omega)
      rw [separatorPC] at done
      have full := fr.trans (ft.weaken (by decide))
      by_cases endArgs : delimiter (head ys)
      · rw [ite_eq_left endArgs] at done
        rw [targetPC,single read endArgs]
        exact ⟨k,t,u,by omega,done,full,one.trans two⟩
      rw [ite_eq_right endArgs] at done
      by_cases comma : head ys = 44
      · rw [ite_eq_left comma] at done
        obtain ⟨tail,rfl⟩ := Control.Path.symbol read.tail.toTokens comma
        obtain ⟨next,used,_⟩ := read.punct (by decide)
        have sz := read.tail.toTokens.tail.length
        change reserve+5+45*n+12+5*(size tail+1) ≤ k at le
        obtain ⟨j,v,y,lo,hv,fv,pc',three⟩ := Control.Path.callNext done (b:=44) (bs:=packed tail)
          atNext (dst:=textpc%L.checkTarget_40) (textstep%L.checkTarget_36 _)
          (by omega : reserve+5+45*n+5*size (spaces tail)+1+7+leading (packed tail)*5 ≤ k)
        rw [read.tail.toTokens.tail.bytes] at pc'
        obtain ⟨l,rfl⟩ := splitGas j 1
        obtain ⟨z,hz,_,four⟩ := hv.advance (rs:=[]) Frame.refl (textstep%L.checkTarget_40 _) l
        have := used.shorter
        have := read.used.shorter
        obtain ⟨p,q,d,spare,ok,fq,five⟩ := ih (gas:=l) hz next pc' (by omega) (by omega)
        rw [anotherPC read]
        exact ⟨p,q,d,spare,ok,(full.trans (fv.weaken (by decide))).trans fq,
          one.trans (two.trans (three.trans (four.trans five)))⟩
      · rw [ite_eq_right comma] at done
        rw [targetPC,wrongSeparator read endArgs comma]
        exact ⟨k,t,u,by omega,done,full,one.trans two⟩
    · rw [targetPC,invalid input valid]
      exact Scalar.badName (dst:=textpc%L.checkTarget_4) h cur valid (textstep%L.checkTarget _) (by omega)

/-! Save the first target's address, validate the entire list, then emit the prompt and wait at the keyboard device. -/

open Entry.Flow.Input (Prompt)
open Entry.Flow.Input.Extended (storePointer)
open Entry.Flow.Input.Extended.Sending (emit region)

theorem showPrompt (inc : Includes P) (h : Active w env shadow req.resume.line req.resume.following
    textpc%L.emitPrompt s m) (saved : RequestAt w shadow r last req xs ys s)
    (msg : Prompt s req.prompt) (enough : 590007 ≤ gas) :
    Matches (Related P) (lift env (Spec.ask (env.state w pending) req))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,t,left,path,fr⟩ := emit msg (budget:=7) enough
  unfold Entry.Flow.Input.Extended.Sending.exec at path
  rw [Block.exit (region:=region) (pc:=textpc%L.waitForInput) (by decide +kernel)] at path
  obtain ⟨u,rep,high,_,eq⟩ := Block.emits h.here.rep path
  rw [ask,eq]
  exact output_match _ (wait inc (h.keep fr (h.toLive.move fr rep high)) (saved.same fr.mem) left)

theorem capture (h : Active w env shadow loc lines textpc%L.inputTargets s m)
    (ch : Checkpoint w shadow r loc lines last xs s) (input : Input r ys) (cur : Cursor last (packed ys) s)
    (msg : Prompt s prompt) (gas : Nat) :
    ∃ t u, Active w env shadow loc lines textpc%L.checkTarget t u ∧
      Checkpoint w shadow r loc lines last xs t ∧ Cursor last (packed ys) t ∧
      Prompt t prompt ∧ bytesAt t 896 (word (positionOf last ys)) ∧
      Console.cycle .terminal (gas+8) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have fit := Nat.lt_of_le_of_lt (Nat.sub_le last (packed ys).length) cur.fits
  obtain ⟨t,path,wr⟩ := storePointer cur.ptr fit 0
  obtain ⟨u,rep,high,eq⟩ := Block.silent h.here.rep path gas
  have small : 896+(word (positionOf last ys)).length = 898 := rfl
  change Entry.Writes s t 896 (word (positionOf last ys)) _ at wr
  have k := LineInput.scratch wr (by decide) (by omega)
  have live := k.live (env:=env) h.toLive (wr.reg _ (by decide)) (wr.reg _ (by decide)) rep high
  have keep : Frames.Keep s t 896 := by
    intro i bs buf range
    exact wr.preserve (by omega) buf (by omega) (by omega)
  refine ⟨t,u,⟨live,h.origin.keep (wr.reg _ (by decide)) (wr.reg _ (by decide)) (wr.reg _ (by decide)),
    (wr.reg _ (by decide)).trans h.column,h.frames.preserve fun buf window => keep buf (by omega)⟩,
    ch.keep keep,⟨cur.fits,cur.size,?_,(wr.reg _ (by decide)).trans cur.ptr,
      (wr.reg _ (by decide)).trans cur.head⟩,?_,wr.bytes (by omega),eq⟩
  · have := cur.fits
    have := cur.size
    have lo : 1024 ≤ last - (packed ys).length := by
      obtain ⟨addr,site,_⟩ := ch.atSite
      exact (Control.Stack.buffer (env:=env) h.toLive site input.suffix).1
    exact wr.preserve (by omega) cur.data (by rw [List.length_append];simp only [List.length_cons,List.length_nil];omega) (.inr (by omega))
  obtain ⟨i,bs,q,lo,hi,mem,a,b,c,ok⟩ := msg.ready
  refine ⟨i,bs,q,lo,hi,?_,(wr.reg _ (by decide)).trans a,(wr.reg _ (by decide)).trans b,
    (wr.reg _ (by decide)).trans c,ok⟩
  rcases lo with rfl | lo
  · exact bytesAt.nil
  exact wr.preserve (by omega) mem (by omega) (.inr (by omega))

def request (prompt : String) (loc : Option Nat) (lines : List Spec.Line) (ys : Code) :=
  (Spec.targets (args ys)).map fun names => Request.mk prompt names ⟨loc,rest ys,lines⟩

theorem targets (inc : Includes P) (h : Active w env shadow loc lines textpc%L.inputTargets s m)
    (ch : Checkpoint w shadow r loc lines last xs s) (input : Input r ys) (cur : Cursor last (packed ys) s)
    (msg : Prompt s prompt) (parsedEq : parsed loc lines xs = request prompt loc lines ys)
    (enough : 2100000 ≤ gas) :
    Matches (Related P) (response env w pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 8
  obtain ⟨a,b,ha,ca,atName,promptAt,ptr,start⟩ := capture h ch input cur msg k
  have := input.length
  have := input.bytes
  obtain ⟨g,t,u,left,done,fr,run⟩ := check ha input atName _ (Nat.le_refl _)
    (by omega : 2000000+5+45*(args ys).length+5*size ys ≤ k)
  rw [start,run,response,parsedEq,request]
  unfold targetPC parse at done
  cases eq : Spec.targets (args ys) with
  | none =>
    change Spec.targets.loop (args ys).length (args ys) = none at eq
    rw [eq] at done
    exact done.syntaxError Control.Repair.correction pending left
  | some names =>
    have result : parsed loc lines xs = some ⟨prompt,names,⟨loc,rest ys,lines⟩⟩ := by
      rw [parsedEq,request,eq];rfl
    have saved : RequestAt w shadow r last ⟨prompt,names,⟨loc,rest ys,lines⟩⟩ xs ys t :=
      ⟨ca.same fr.mem,result,input,ptr.same fr.mem,eq,rfl⟩
    change Spec.targets.loop (args ys).length (args ys) = some names at eq
    rw [eq] at done
    exact showPrompt (pending:=pending) inc done saved (promptAt.keep fr) (by omega)

end GWBasic.Proofs.Text.NumericInput
