import GWBasic.Proofs.Text.Terminal.Loop
import GWBasic.Proofs.Text.Control.Marker
import GWBasic.Proofs.Text.Statement.Handler

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active SourceAt Tail Tokens)
open Interactive.Entry (Frame get_put splitGas encoded)
open Kraken.AArch64 (MachineData MachineState)
open Spec (Code spaces Datum)
open Statement (Fragment Cursor normalized handler body Command Handler route)
open Expression (Input)
open Expression.Temps (Count skipCost)
open Interactive.Entry.Flow (packed head space_free)
open Interactive.Entry.Store.Extended (CodeOK)
open Screen (mark Aligned)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {loc : Option Nat} {gas j a last : Nat} {b : UInt8} {xs : Code} {r : Fragment}
  {P : Invariant} {pending : Spec.Pending} {key : Setting} {v : Datum} {tail : Code}

/-! Recover each of the four statement names dispatched to screenCommand. Identifier boundaries and the statement splitter agree even when the arguments are malformed. -/

def Setting.marker (key : Setting) := mark key.tag.toUInt8

private theorem names : ∀ b : UInt8, (if b = 0 ∨ b = 39 then Handler.endLine else route b) = .screen →
    b = 153 ∨ b = 154 ∨ b = 155 ∨ b = 156 := by decide +kernel

theorem start (ok : CodeOK r.encoded.body) (eq : handler (body r) = .screen) :
    ∃ key : Setting, ∃ xs, normalized r = key.marker :: xs ∧ Tail r xs ∧ Aligned xs := by
  rw [Statement.physical ok] at eq
  have tag : ∃ key : Setting, head (normalized r) = key.tag.toUInt8 := by
    rcases names _ eq with h | h | h | h
    · exact ⟨.screen, h⟩
    · exact ⟨.color, h⟩
    · exact ⟨.width, h⟩
    · exact ⟨.locate, h⟩
  obtain ⟨key, byte⟩ := tag
  have full := Tail.start ok
  obtain ⟨xs, first⟩ := full.toTokens.character byte
    (by intro kw; cases kw <;> cases key <;> decide) (by cases key <;> decide)
  rw [first] at full
  exact ⟨key, xs, first, full.afterMarker (by cases key <;> rfl),
    Screen.afterMarker first (by cases key <;> decide)⟩

theorem spec (cmd : Command w env) (start : normalized cmd.row = key.marker :: xs)
    (a : Tokens xs) : cmd.spec = control key w env cmd.pending cmd.loc cmd.following (spaces xs) := by
  obtain ⟨parsed, name, trim⟩ := cmd.readName key.name start a
    (by cases key <;> decide) (by cases key <;> decide) (by cases key <;> intro <;> rfl)
  simp only [Command.spec, Spec.Session.dispatch, parsed, name, trim]
  cases key <;> rfl

/-! The same field reader and effect proofs apply at the prompt and inside a stored program. -/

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
    Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq correct

theorem storedCommand (cmd : Control.Running w env shadow) (eq : handler (body cmd.row) = .screen) :
    Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq correct

end GWBasic.Proofs.Text.Terminal
