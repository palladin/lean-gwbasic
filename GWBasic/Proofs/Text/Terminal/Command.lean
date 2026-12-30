import GWBasic.Proofs.Text.Terminal.Source
import GWBasic.Proofs.Text.Control.Invalid

/-! The same field reader and effect proofs apply at the prompt and inside a stored program. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)
open Control.Path (exec more reach)
open Interactive.Entry.Test (Case Checks)
open Evaluation (Focus)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Rest delimiter)
open Interactive.Entry (encoded encoded_append output_match)
variable {rs : List XReg} {newEnv : Runtime}
open Spec.Text (colorCode)
open Evaluation (resume)
variable {raw tail : Code} {k : Action.Done Args} {steps : List Nat}
open Expression.Temps (At Kept skipCost)
variable {cs : List Case} {idx : Nat}
open Expression (Consumed Growth trimmed)
open Statement (normalized handler body Command Handler route spelling)
open Interactive.Entry.Flow (Shape split_spaces space_free)
open Screen (mark Aligned)
open Record (unpack)


theorem correct (cmd : Command w env) (eq : handler (body cmd.row) = .screen)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (active : Active w env shadow cmd.loc cmd.following textpc%L.screenCommand s m)
    (cur : Cursor last (body cmd.row) s) (scratch : Count m.data 0) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨key,xs,first,tail,aligned⟩ := start cmd.ok eq
  rw [spec cmd first tail.toTokens]
  rw [Statement.physical cmd.ok,first] at cur
  have bytes : packed (key.marker :: xs) = key.tag.toUInt8 :: packed xs := by cases key <;> rfl
  change Cursor last (packed (key.marker :: xs)) s at cur
  rw [bytes] at cur
  have tag : s.get .X1 = .ofNat 64 key.tag := by rw [cur.head];cases key <;> rfl
  have input : Input cmd.row (spaces xs) := ⟨tail.spaced,aligned.spaces,space_free _⟩
  have cost := Evaluation.skipBound tail
  unfold Statement.reserve at enough
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs+6)
  obtain ⟨t,a,fr,ha,count,slots,ea⟩ := initial active tag scratch (j+skipCost xs+1)
  have f : Frame t (t.put .X2 464) [.X2] := Frame.refl.put (by decide)
  obtain ⟨b,hb,high,eb⟩ := ha.advance f (textstep%L.screenCommand_20 _) (j+skipCost xs)
  have count' : Count b.data 0 := (high.memory _ _ (by decide) (by decide)).trans count
  obtain ⟨u,c,h,ec⟩ := advance cmd.ok input tail.toTokens ((src.keep fr).keep f) hb
    (Control.Reference.keep (Control.Reference.keep cur fr) f) count' (slots.keep (.upper high))
    (by rw [get_put,ite_eq_left rfl];rfl) (by simpa using input.length) j
  rw [←Nat.add_assoc j,ea,eb,ec]
  exact read h (by have := Evaluation.bound input;omega)

theorem direct (cmd : Statement.Direct w env shadow) (eq : handler (body cmd.row) = .screen) :
    Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact correct cmd.command eq (.direct cmd.buffer)
    (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.scratch cmd.enough

theorem storedCommand (cmd : Control.Running w env shadow) (eq : handler (body cmd.row) = .screen) :
    Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [eq] at here
  exact correct cmd.command eq (.stored cmd.position cmd.base cmd.mode cmd.number)
    here cmd.cursor cmd.scratch cmd.enough

end GWBasic.Proofs.Text.Terminal
