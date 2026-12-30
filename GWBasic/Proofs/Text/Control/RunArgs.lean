import GWBasic.Proofs.Text.Control.RunAction
import GWBasic.Proofs.Interactive.Control.Split

/-! RUN restarts the program with an optional line number. The dot is
a syntax error. All other arguments use the session's typed expressions. -/

namespace GWBasic.Proofs.Text.Control.Run

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas SpaceLoop)
open Interactive.Entry.Flow (packed head size splitArgs split_cons split_spaces begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

def region : Block.Region where
  cut pc := pc == textpc%L.runAll || pc == textpc%L.runFrom ||
    pc == textpc%L.syntax || pc == textpc%L.runType

noncomputable def exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

theorem drop : Drop region textpc%L.run textpc%L.runArgument := by
  constructor
  · intro gas s; exact more (textstep%L.run s)
  · change SpaceLoop exec textpc%L.runSpace textpc%L.runArgument
    space_steps more (textstep%L.runSpace) (textstep%L.runSpace_4)
      (textstep%L.runSpace_8) (textstep%L.runSpace_12)
      (textstep%L.runSpace_16) (textstep%L.runSpace_20)

def tests : List Interactive.Entry.Test.Case :=
  [⟨.eq,0,textpc%L.runAll⟩,⟨.eq,39,textpc%L.runAll⟩,⟨.eq,58,textpc%L.runAll⟩,
   ⟨.eq,46,textpc%L.syntax⟩,⟨.lt,48,textpc%L.runType⟩,⟨.lt,58,textpc%L.runFrom⟩]

theorem check : Interactive.Entry.Test.Checks exec .X1 textpc%L.runType textpc%L.runArgument tests := by
  text_chain L.runArgument to L.runType

def branch (b : UInt8) : Int64 :=
  if delimiter b then textpc%L.runAll else
  if b = 46 then textpc%L.syntax else if digit b then textpc%L.runFrom else textpc%L.runType

theorem target : ∀ b : UInt8, Interactive.Entry.Test.select textpc%L.runType (CPU.widen b) tests =
    branch b := by decide +kernel

theorem cut : ∀ b, region.cut (branch b) = true := by
  intro b;unfold branch;repeat' first | decide +kernel | split

variable {w shadow : Spec.Workspace} {env : Runtime} {s : CPU.State}
  {m : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas n stop : Nat} {P : Invariant}
  {r : Fragment} {xs : Code}

theorem other (env : Spec.Environment) (st : Spec.State) (pos : Spec.Cursor)
    (ne : xs ≠ []) (dot : ¬begins (.char '.') xs) :
    Spec.Session.runProgram .terminal env st pos xs =
      match Spec.lineNumber xs with
      | some (n, _) => Spec.Session.lift env.clear (Spec.executeStatement .terminal st pos (.run (some n)))
      | none => Spec.Session.runFile .terminal env st pos.line xs := by
  rw [Spec.Session.runProgram]
  · cases Spec.lineNumber xs <;> rfl
  · exact ne
  · exact fun _ h => dot ⟨_,h⟩

theorem specification (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (ok : Interactive.Entry.Store.Extended.CodeOK r.encoded.body)
    (start : normalized r = .keyword .run :: xs) (a : Tokens xs) :
    Spec.Session.dispatch .terminal env (env.state w pending) ⟨loc,r.source.body,lines⟩ =
      Spec.Session.runProgram .terminal env (env.state w pending)
        ⟨loc,(splitArgs (unpack (spaces xs))).2,lines⟩ (splitArgs (unpack (spaces xs))).1 := by
  have parsed := Statement.semantic ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators r.source.body = .keyword .run :: unpack xs at parsed
  rw [Spec.Session.dispatch]
  dsimp only
  rw [parsed,←a.source,split_spaces]
  rfl

end GWBasic.Proofs.Text.Control.Run
