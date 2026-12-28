import GWBasic.Proofs.Interactive.Control.Resume

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

verify_pc L.nextStatement
verify_pc L.listNext_24

variable {s : Spec.State} {loc : Option Nat} {m : CPU.State} {p : Spec.Cursor}
  {stop gas : Nat} {lines : List Spec.Line}

private theorem tick {entry : Int64}
    (act : ∀ s, atInstruction entry s =
      .ok (.tick, located (CPU.returnPC s .X30) s))
    (m : CPU.State) (gas : Nat) :
    exec (gas+1) entry m =
      .impure .checkBreak fun answer =>
        .pure (.next (.running none (located (if answer then pc%L.Linterrupt else CPU.returnPC m .X30) m))) := by
  have step := act m
  unfold atInstruction at step
  rw [exec, segment, advance]
  unfold located at *
  rw [step]
  refine congrArg (Freer.impure _) (funext ?_)
  intro b
  cases b <;> rfl

theorem nextStatement (point : Point s p stop m) (enough : 2 ≤ gas) :
    Sim (Spec.poll s p.line (.statement p)) (exec gas pc%L.nextStatement m) := by
  have act (s : CPU.State) : atInstruction pc%L.device_tick s =
      .ok (.tick, located (CPU.returnPC s .X30) s) := by
    rw [fetch pc%L.device_tick (by decide)]; rfl
  obtain ⟨k, rfl⟩ := splitGas gas 2
  rw [more (step%L.nextStatement _), tick act, CPU.returnPC, get_put, ite_eq_left rfl]
  apply Matches.request
  intro answer
  cases answer
  · have link : Frame m (m.put .X30 pc%L.nextStatement_4) [.X30] := Frame.refl.put (by decide)
    have fr : Frame m (located pc%L.nextStatement_4 (m.put .X30 pc%L.nextStatement_4)) [.X30] := ⟨rfl, link.reg⟩
    exact .next (.running (.statement ((point.keep fr).pending _) rfl rfl))
  · have br := ((point.active.link pc%L.nextStatement_4).located pc%L.Linterrupt).pending (.interrupted p.line)
    exact .next (.running (.interrupted br rfl rfl))

theorem nextListing (row : Row s loc lines m) (enough : 2 ≤ gas) :
    Sim (Spec.poll s loc (.listing loc lines)) (exec gas pc%L.listNext_24 m) := by
  have act (s : CPU.State) : atInstruction pc%L.device_listing s =
      .ok (.tick, located (CPU.returnPC s .X30) s) := by
    rw [fetch pc%L.device_listing (by decide)]; rfl
  obtain ⟨k, rfl⟩ := splitGas gas 2
  rw [more (step%L.listNext_24 _), tick act, CPU.returnPC, get_put, ite_eq_left rfl]
  apply Matches.request
  intro answer
  cases answer
  · have active := ((row.active.link pc%L.writeLine).located pc%L.writeLine).pending (.listing loc lines)
    refine .next (.running (.listing ⟨active, ?_⟩ rfl rfl))
    have get (pc : Int64) (t : CPU.State) (r : XReg) : (located pc t).get r = t.get r := rfl
    simpa [get, get_put] using row.interval
  · have br := ((row.active.link pc%L.writeLine).located pc%L.Linterrupt).pending (.interrupted loc)
    exact .next (.running (.interrupted br rfl rfl))

end GWBasic.Proofs.Interactive.Entry.Flow
