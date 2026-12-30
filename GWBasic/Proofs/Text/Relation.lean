import GWBasic.Proofs.Text.Boot
import GWBasic.Proofs.Text.Listing.Wait

/-! States at which the two interactive cycles are synchronized. -/

namespace GWBasic.Proofs.Text

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)

abbrev Invariant := Spec.Session.Context → Capture → MachineState → Prop

inductive Related (P : Invariant) : Spec.Session.Context → State → Prop where
  | listing {s m} (waiting : Control.Listing.Suspended s m) : Related P s (.running none m)
  | program {s m} (waiting : Control.Suspended s m) : Related P s (.running none m)
  | paused {s m} (waiting : Statement.Suspended s m) : Related P s (.running none m)
  | running {s c m} (active : P s c m) : Related P s (.running c m)
  | prompt {w env packed s m} {e : Spec.Keyboard.State} {t} (ready : Ready packed s m) (work : Saved w env packed s m)
      (ok : LineOK e.line) (rep : Keyboard.Represents e t) :
      Related P (editing w env e) (.input t m)
  | editing {w : Waiting} {ctx : Spec.Session.Context} {s : Spec.Keyboard.State}
      {t m : MachineState} (ok : LineOK s.line) (rep : Keyboard.Represents s t)
      (pending : Mem.loadBytes m.data.dmem 876 1 ≠ some [0])
      (submit : ∀ line t, LineOK line → Transferred m line t →
        P (w.enter ctx ⟨.ready, line⟩) none t) :
      Related P (w.enter ctx s) (.input t m)

variable {P : Invariant}

theorem Returned.matches {x y} (h : Returned x y) : Matches (Related P) x y := by
  cases h with
  | close => exact .close
  | prompt bs ready saved =>
    exact Entry.output_match bs (.next (.prompt ready saved LineOK.empty Reader.empty_editor))

end GWBasic.Proofs.Text
