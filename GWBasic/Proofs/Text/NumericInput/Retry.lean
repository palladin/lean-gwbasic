import GWBasic.Proofs.Text.NumericInput.Arrival
import GWBasic.Proofs.Text.Prefix

/-! Malformed replies emit a diagnostic and restore the cursor before re-executing INPUT. The original prompt, including its punctuation, is parsed afresh. -/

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

open Entry.Extended.Diagnostic (Message region)

verify_text L.redoInput_144 .. L.redoInput_152
verify_text L.answerReady_12 .. L.answerReady_20

def retry (env : Runtime) (w : Spec.Workspace) (req : Request) :=
  Spec.emit "?Redo from start\r\n" (Spec.ask (state env w req) req)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1500000 in
private theorem notice : Message textpc%L.redoInput textpc%L.redoInput_144
    (encoded "?Redo from start\r\n") :=
  Message.append (b := textpc%L.redoInput_64)
    (xs := encoded "?Redo fr") (ys := encoded "om start\r\n")
    (by emit_text_bytes) (Message.append (b := textpc%L.redoInput_128)
      (xs := encoded "om start") (ys := encoded "\r\n")
      (by emit_text_bytes) (by emit_text_bytes))

theorem redo (enter : Enter P) (live : Live w env shadow textpc%L.redoInput s m)
    (stack : Frames.Represents w shadow env.stack s) (zero : s.get .X13 = 0)
    (saved : RequestAt w shadow r last req xs ys s) (enough : 4000086 ≤ gas) :
    Matches (Related P) (lift env (retry env w req))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 54
  obtain ⟨a,fr,out⟩ := notice.frame s 0
  obtain ⟨b,rep,high,_,eq⟩ := Block.append (region:=region) (g:=54) (dst:=located textpc%L.redoInput_144 a)
    (bs:=encoded "?Redo from start\r\n") live.here.rep out j
  obtain ⟨k,rfl⟩ := splitGas j 31
  obtain ⟨g,t,u,left,_,src,active,cur,run⟩ := restore (env:=env) (live.move fr rep high)
    (stack.same fr.mem) ((fr.reg _ (by decide)).trans zero) (saved.checkpoint.same fr.mem)
    (dst:=textpc%L.redoInput_152) (textstep%L.redoInput_144 _) (textstep%L.redoInput_148 _) k
  obtain ⟨l,rfl⟩ := splitGas g 1
  obtain ⟨z,ha,_,path⟩ := active.advance (rs:=[]) Frame.refl (textstep%L.redoInput_152 _) l
  have next := enter (gas:=l) saved.checkpoint.ok saved.checkpoint.start src ha cur (by omega) (.answer req)
  rw [response,saved.request] at next
  rw [eq,run,path,retry,Spec.emit,lift,Entry.map_output]
  exact output_match _ next

theorem ready (live : Live w env shadow textpc%L.answerReady_12 s m)
    (stack : Frames.Represents w shadow env.stack s) (zero : s.get .X13 = 0)
    (saved : RequestAt w shadow r last req xs ys s) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ t.mem = s.mem ∧
      SourceAt w shadow r t req.resume.line req.resume.following last ∧
      Active w env.reset shadow req.resume.line req.resume.following textpc%L.inputPass t u ∧
      t.get .X6 = 63995 ∧
      Console.cycle .terminal (gas+32) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨k,t,u,left,same,src,active,_,run⟩ := restore (env:=env) live stack zero saved.checkpoint
    (dst:=textpc%L.answerReady_20) (textstep%L.answerReady_12 _) (textstep%L.answerReady_16 _) (gas+1)
  obtain ⟨g,rfl⟩ := splitGas k 1
  have fr : Frame t (t.put .X6 63995) [.X6] := Frame.refl.put (by decide)
  obtain ⟨z,ha,_,path⟩ := active.advance fr (textstep%L.answerReady_20 _) g
  exact ⟨g,_,z,by omega,fr.mem.trans same,src.keep fr,ha,by simp [get_put],run.trans path⟩

end GWBasic.Proofs.Text.NumericInput
