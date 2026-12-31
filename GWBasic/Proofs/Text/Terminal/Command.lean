import GWBasic.Proofs.Text.Terminal.Loop
import GWBasic.Proofs.Text.Screen.KeySpec
import GWBasic.Proofs.Text.Statement.Handler

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active SourceAt Tail Tokens)
open Interactive.Entry (Frame get_put splitGas encoded)
open Kraken.AArch64 (MachineData MachineState)
open Spec (Code spaces Datum)
open Statement (Fragment Cursor normalized handler body Command Handler route spelling)
open Expression (Input args rest)
open Expression.Temps (Count skipCost)
open Interactive.Entry.Flow (packed head splitArgs Shape split_spaces space_free)
open Interactive.Entry.Store.Extended (CodeOK)
open Screen (mark Aligned)
open Record (unpack)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {loc : Option Nat} {gas j a last : Nat} {b : UInt8} {xs : Code} {r : Fragment}
  {P : Invariant} {pending : Spec.Pending} {key : Setting} {v : Datum} {tail : Code}

/-! Recover each of the four statement names dispatched to screenCommand. Identifier boundaries and the statement splitter agree even when the arguments are malformed. -/

def Setting.marker (key : Setting) := mark key.tag.toUInt8

private theorem names : ∀ b : UInt8, (if b = 0 ∨ b = 39 then Handler.endLine else route b) = .screen →
    b = 153 ∨ b = 154 ∨ b = 155 ∨ b = 156 := by decide +kernel

theorem start (ok : CodeOK r.encoded.body) (eq : handler (body r) = .screen) :
    ∃ key : Setting, ∃ xs, normalized r = key.marker :: xs ∧ Tail r xs ∧ Aligned xs := by
  have tokens := Tail.start ok
  rw [Statement.physical ok] at eq
  cases first : normalized r with
  | nil => rw [first] at eq;contradiction
  | cons t xs =>
    rw [first] at tokens eq
    simp only [handler,Statement.first_token] at eq
    have name : ∃ key : Setting, t = key.marker := by
      cases t with
      | keyword kw => cases kw <;> contradiction
      | char d =>
        have code := Statement.char_code tokens.ok
        rcases names d.toNat.toUInt8 eq with h|h|h|h <;> rw [h] at code <;> rw [←code]
        · exact ⟨.screen,rfl⟩
        · exact ⟨.color,rfl⟩
        · exact ⟨.width,rfl⟩
        · exact ⟨.locate,rfl⟩
      | numeric v => cases v <;> contradiction
      | _ => contradiction
    obtain ⟨key,rfl⟩ := name
    refine ⟨key,xs,rfl,tokens.drop ?_,Screen.afterMarker first (by cases key <;> decide)⟩
    have shape : Shape .code (spelling key.name ++ unpack xs) := by cases key <;> exact tokens.shape
    cases key with
    | screen | locate =>
      change Shape .code (_ :: _ :: _ :: _ :: _ :: _ :: unpack xs) at shape
      exact shape.step.step.step.step.step.step
    | color | width =>
      change Shape .code (_ :: _ :: _ :: _ :: _ :: unpack xs) at shape
      exact shape.step.step.step.step.step

theorem spec (cmd : Command w env) (start : normalized cmd.row = key.marker :: xs)
    (a : Tokens xs) : cmd.spec = control key w env cmd.pending cmd.loc cmd.following (spaces xs) := by
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  have spelling' : unpack (key.marker :: xs) = spelling key.name ++ unpack xs := by cases key <;> rfl
  rw [spelling'] at parsed
  have name := Statement.spelled (ds:=key.name.toList) (by cases key <;> decide)
    (Statement.identifier_edge start (by cases key <;> decide)).split
  have read : Spec.identifier (spelling key.name ++ (splitArgs (unpack xs)).1) =
      (key.name,(splitArgs (unpack xs)).1) := by simpa [spelling,splitArgs] using name
  have split : Spec.Parser.splitStatement (spelling key.name ++ unpack xs) =
      (spelling key.name ++ (splitArgs (unpack xs)).1,(splitArgs (unpack xs)).2) := by cases key <;> rfl
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed,split,control,args,rest,←a.source,split_spaces]
  dsimp only
  cases key <;> simp only [Setting.name,spelling] at read ⊢ <;> simp only [read] <;> rfl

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
