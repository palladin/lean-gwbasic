import GWBasic.Proofs.Text.NumericInput.Tokenize
import GWBasic.Proofs.Text.LineInput.Save

/-! The six bytes at 890 identify the original INPUT statement. The two bytes at 896 locate its first target. Both survive the keyboard editor and the numeric scanner. -/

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

def parsed (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  Spec.inputRequest (args (spaces xs)) ⟨loc,rest (spaces xs),lines⟩

structure Checkpoint (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (xs : Code) (s : CPU.State) : Prop where
  ok : CodeOK r.encoded.body
  start : Statement.normalized r = .keyword .input :: xs
  atSite : ∃ addr, Frames.Site w shadow r s loc lines last addr ∧
    bytesAt s 890 (savedBytes (positionOf last (.keyword .input :: xs)) addr (loc.getD 0))

theorem Checkpoint.keep (h : Checkpoint w shadow r loc lines last xs s) (k : Frames.Keep s t 896) :
    Checkpoint w shadow r loc lines last xs t := by
  obtain ⟨addr,site,mem⟩ := h.atSite
  exact ⟨h.ok,h.start,addr,k.site site,k mem (.inl ⟨by decide,Nat.le_refl _⟩)⟩

theorem Checkpoint.same (h : Checkpoint w shadow r loc lines last xs s) (mem : t.mem = s.mem) :
    Checkpoint w shadow r loc lines last xs t := h.keep fun buf _ => buf.same mem

structure Targets (r : Fragment) (last : Nat) (req : Request) (ys : Code) (s : CPU.State) : Prop where
  input : Input r ys
  pointer : bytesAt s 896 (word (positionOf last ys))
  names : Spec.targets (args ys) = some req.names
  tail : rest ys = req.resume.body

theorem Targets.same (h : Targets r last req ys s) (mem : t.mem = s.mem) :
    Targets r last req ys t :=
  ⟨h.input,h.pointer.same mem,h.names,h.tail⟩

structure RequestAt (w shadow : Spec.Workspace) (r : Fragment) (last : Nat)
    (req : Request) (xs ys : Code) (s : CPU.State) : Prop where
  checkpoint : Checkpoint w shadow r req.resume.line req.resume.following last xs s
  request : parsed req.resume.line req.resume.following xs = some req
  targets : Targets r last req ys s

theorem RequestAt.keep (h : RequestAt w shadow r last req xs ys s) (k : Frames.Keep s t 898) :
    RequestAt w shadow r last req xs ys t :=
  ⟨h.checkpoint.keep (k.lower (by decide)),h.request,
    h.targets.input,k h.targets.pointer (.inl ⟨by decide,Nat.le_refl _⟩),h.targets.names,h.targets.tail⟩

theorem RequestAt.same (h : RequestAt w shadow r last req xs ys s) (mem : t.mem = s.mem) :
    RequestAt w shadow r last req xs ys t := h.keep fun buf _ => buf.same mem

theorem RequestAt.scan (h : RequestAt w shadow r last req xs ys s) (kept : Intact s t) :
    RequestAt w shadow r last req xs ys t :=
  h.keep fun buf range => kept.bytes buf (by omega) (by omega)

theorem restore {call : Int64} (h : Live w env shadow pc s m)
    (stack : Frames.Represents w shadow env.stack s) (zero : s.get .X13 = 0)
    (saved : Checkpoint w shadow r loc lines last xs s)
    (mov : Block.atInstruction pc s = .ok (.internal,located call (s.put .X8 888)))
    (bl : Block.atInstruction call (s.put .X8 888) = .ok (.internal,located textpc%L.restoreFrame
      ((s.put .X8 888).put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (first : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (second : call ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ t.mem = s.mem ∧ SourceAt w shadow r t loc lines last ∧
      Active w env.reset shadow loc lines dst t u ∧ Cursor last (packed (.keyword .input :: xs)) t ∧
      Console.cycle .terminal (gas+31) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have fr : Frame s (s.put .X8 888) [.X8] := Frame.refl.put (by decide)
  obtain ⟨b,step,rep,kept⟩ := Block.single h.here.rep first mov
  obtain ⟨addr,site,mem⟩ := (saved.same fr.mem).atSite
  have suf := Tail.start saved.ok
  rw [saved.start] at suf
  obtain ⟨g,t,u,left,same,src,a,cur,_,eq⟩ := Control.Stack.restoreAt (env:=env.reset) (h.move fr rep kept)
    (stack.same fr.mem) ((fr.reg _ (by decide)).trans zero) site suf.suffix (i:=888) mem
    (by simp [get_put]) (by decide) bl gas second
  exact ⟨g,t,u,left,same.trans fr.mem,src,a,cur,(Statement.internal_cycle step _).trans eq⟩

end GWBasic.Proofs.Text.NumericInput
