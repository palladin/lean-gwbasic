import GWBasic.Proofs.Interactive.Store.Valid

/-! A prompt has a shared editor state and a represented BASIC workspace.
After a break poll, the statement proof supplies the relation for resuming
execution. The keyboard cases below are independent of that continuation. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.Core GWBasic.AArch64

abbrev Running := Spec.State → Capture → CPU.State → Prop

inductive Related (r : Running) : Spec.Session.State → Model.State → Prop where
  | input {w m} {e : Spec.Keyboard.State} (work : Store.Valid w ∧ Stored w m) (line : LineOK e.line) :
      Related r (.input e w) (.input e m)
  | running {s c m} (work : r s c m) : Related r (.running s) (.running c m)

variable {r : Running} {w : Spec.Workspace} {m : CPU.State}

theorem output_match {S T} {R : S → T → Prop} (bs : List UInt8)
    {x : Cycle S} {y : Cycle T} (h : Matches R x y) :
    Matches R (output bs x) (output bs y) := by
  induction bs with
  | nil => exact h
  | cons _ _ ih => exact .request _ fun _ => ih

theorem map_output {S T} (f : S → T) (bs : List UInt8) (x : Cycle S) :
    mapNext f (output bs x) = output bs (mapNext f x) := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => exact congrArg (Freer.impure _) (funext fun _ => ih)

private def inEditor (r : Running) (w : Spec.Workspace) (m : AArch64.CPU.State)
    (x : Cycle Spec.Keyboard.State) : Prop :=
  Matches (Related r) (mapNext (fun e => .input e w) x) (mapNext (fun e => .input e m) x)

private theorem nextEditor (work : Store.Valid w ∧ Stored w m) (e : Spec.Keyboard.State)
    (ok : LineOK e.line) (bytes : List UInt8) :
    inEditor r w m (output bytes (.pure (.next e))) := by
  unfold inEditor
  rw [map_output, map_output]
  exact output_match bytes (.next (.input work ok))

/-- The state invariant is closed under editing, including reaching
capacity, erasing from an empty line, and submitting the whole line. -/
theorem keyboard {e : Spec.Keyboard.State} (work : Store.Valid w ∧ Stored w m) (ok : LineOK e.line) :
    Matches (Related r)
      (mapNext (fun e => .input e w) (Spec.Keyboard.cycle e))
      (mapNext (fun e => .input e m) (Spec.Keyboard.cycle e)) := by
  rcases e with ⟨phase, line⟩
  change LineOK line at ok
  cases phase with
  | startup =>
    apply Matches.request
    intro _
    change inEditor r w m (output banner Spec.Keyboard.prompt)
    unfold inEditor
    rw [map_output, map_output]
    exact output_match _ (nextEditor work ⟨.editing, []⟩ LineOK.empty [79, 107, 13, 10])
  | ready => exact .close
  | editing =>
    apply Matches.request
    intro k
    change inEditor r w m (Spec.Keyboard.edit line k)
    cases k with
    | eof => exact .close
    | enter => exact nextEditor work ⟨.ready, line⟩ ok [13, 10]
    | backspace =>
      rw [Spec.Keyboard.edit]
      split
      · exact nextEditor work ⟨.editing, line⟩ ok []
      · exact nextEditor work ⟨.editing, line.dropLast⟩ ok.erase [8, 32, 8]
    | text b printable =>
      rw [Spec.Keyboard.edit]
      split
      · rename_i room
        exact nextEditor work ⟨.editing, line ++ [b]⟩ (ok.append room printable) [b]
      · exact nextEditor work ⟨.editing, line⟩ ok [7]

end GWBasic.Proofs.Interactive.Entry
