import GWBasic.Proofs.Interactive.Control.Resume

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

verify_pc 4364
verify_pc 6068

variable {s : Spec.State} {loc : Option Nat} {m : CPU.State} {p : Spec.Cursor}
  {stop gas : Nat} {lines : List Spec.Line}

private theorem tick {entry : Int64}
    (act : ∀ s, atInstruction entry s =
      .ok (.tick, located (CPU.returnPC s .X30) s))
    (m : CPU.State) (gas : Nat) :
    exec (gas+1) entry m =
      .impure .checkBreak fun answer =>
        .pure (.next (.running none (located (if answer then 4 else CPU.returnPC m .X30) m))) := by
  have step := act m
  unfold atInstruction at step
  rw [exec, segment, advance]
  unfold located at *
  rw [step]
  refine congrArg (Freer.impure _) (funext ?_)
  intro b
  cases b <;> rfl

theorem nextStatement (point : Point s p stop m) (enough : 2 ≤ gas) :
    Sim (Spec.poll s p.line (.statement p)) (exec gas 4364 m) := by
  have act (s : CPU.State) : atInstruction 12096 s =
      .ok (.tick, located (CPU.returnPC s .X30) s) := by
    rw [fetch 12096 (by decide)]; rfl
  obtain ⟨k, rfl⟩ := splitGas gas 2
  rw [more (at4364 _), tick act, CPU.returnPC, get_put, ite_eq_left rfl]
  apply Matches.request
  intro answer
  cases answer
  · have link : Frame m (m.put .X30 4368) [.X30] := Frame.refl.put (by decide)
    have fr : Frame m (located 4368 (m.put .X30 4368)) [.X30] := ⟨rfl, link.reg⟩
    exact .next (.running (.statement ((point.keep fr).pending _) rfl rfl))
  · have br := ((point.active.link 4368).located 4).pending (.interrupted p.line)
    exact .next (.running (.interrupted br rfl rfl))

theorem nextListing (row : Row s loc lines m) (enough : 2 ≤ gas) :
    Sim (Spec.poll s loc (.listing loc lines)) (exec gas 6068 m) := by
  have act (s : CPU.State) : atInstruction 12100 s =
      .ok (.tick, located (CPU.returnPC s .X30) s) := by
    rw [fetch 12100 (by decide)]; rfl
  obtain ⟨k, rfl⟩ := splitGas gas 2
  rw [more (at6068 _), tick act, CPU.returnPC, get_put, ite_eq_left rfl]
  apply Matches.request
  intro answer
  cases answer
  · have active := ((row.active.link 6072).located 6072).pending (.listing loc lines)
    refine .next (.running (.listing ⟨active, ?_⟩ rfl rfl))
    have get (pc : Int64) (t : CPU.State) (r : XReg) : (located pc t).get r = t.get r := rfl
    simpa [get, get_put] using row.interval
  · have br := ((row.active.link 6072).located 4).pending (.interrupted loc)
    exact .next (.running (.interrupted br rfl rfl))

end GWBasic.Proofs.Interactive.Entry.Flow
