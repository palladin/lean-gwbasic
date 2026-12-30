import GWBasic.Proofs.Text.NumericInput.Arrival
import GWBasic.Proofs.Text.NumericInput.Validate
import GWBasic.Proofs.Interactive.Input.Emit
import GWBasic.Proofs.Interactive.Input.Saved

/-! Save the first target's address, validate the entire list, then emit the prompt and wait at the keyboard device. -/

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
