import GWBasic.Proofs.Text.Entry
import GWBasic.Proofs.Interactive.Classify

/-! State at the command prompt, before and after the submission vector.
The low-memory representation uses the packed program. Additional text
mode state survives in both the low and high memory ranges. -/

namespace GWBasic.Proofs.Text

open Core AArch64 Interactive
open Interactive.Entry (located get_put)
open Kraken.AArch64 (MachineState XReg MachineData)

/-- The general-purpose CPU relation plus the live text runtime registers. -/
structure Ready (w : Spec.Workspace) (s : CPU.State) (m : MachineState) : Prop where
  stored : Stored w s
  rep : Block.Represents s m
  base : m.data.regs.X26 = 65536
  stack : m.data.regs.SP = 262144
  slot : ∃ bs, Mem.loadBytes m.data.dmem 65936 8 = some bs

/-- Only the input buffer, frame depth byte and stack save slot may
change between a prompt and entry to the token scanner. -/
structure Preserved (s : CPU.State) (m : MachineState) (t : CPU.State) (u : MachineState) : Prop where
  low : ∀ i, 256 ≤ i → i < 65536 → i ≠ 877 →
    t.read (.ofNat 64 i) = s.read (.ofNat 64 i)
  high : ∀ p : Word, ∀ n : Nat, 65536 ≤ p.toNat → p.toNat + n ≤ 262144 →
    p.toNat + n ≤ 65936 ∨ 65944 ≤ p.toNat →
    Mem.loadBytes u.data.dmem p n = Mem.loadBytes m.data.dmem p n

theorem Preserved.trans {s m t u v a} (first : Preserved s m t u) (last : Preserved t u v a) :
    Preserved s m v a :=
  ⟨fun i lo hi ne => (last.low i lo hi ne).trans (first.low i lo hi ne),
   fun p n lo hi ne => (last.high p n lo hi ne).trans (first.high p n lo hi ne)⟩

namespace Ready

def initial : CPU.State := ({} : CPU.State).put .X26 65536

theorem boot : Ready {} initial Console.workspace := by
  have h := Stored.initial
  refine ⟨⟨h.capacity, ?_, .inl ⟨rfl, ?_⟩, h.listing.same rfl,
    h.idle.same rfl, h.typed, fun i k => (h.values i k).same rfl⟩,
    ⟨⟨rfl, ?_, ?_, rfl, rfl, rfl⟩, ?_⟩, rfl, rfl, ⟨_, Entry.workspace_slot⟩⟩
  · simp [initial, CPU.State.put, CPU.State.get]
  · simp [initial, CPU.State.put, CPU.State.get]
  · intro r
    simp only [initial, get_put]
    cases r <;> simp [CPU.State.get] <;> rfl
  · intro a ha
    rw [show initial.mem = ∅ from rfl]
    simpa using workspace_zero a (by omega)
  · rw [ImageIndex.size]
    constructor <;> simp [initial, CPU.State.get, CPU.State.put, CPU.returnPC] <;> decide +kernel

private theorem same_memory {s v t u : MachineState} {line : List UInt8}
    (a : Transferred s line t) (b : Transferred v line u) (same : s.data.dmem = v.data.dmem)
    (p : Word) (bound : p.toNat < 65536) :
    Mem.loadBytes t.data.dmem p 1 = Mem.loadBytes u.data.dmem p 1 := by
  by_cases outside : line.length < p.toNat
  · rw [a.preserved _ _ outside (by omega), b.preserved _ _ outside (by omega), same]
  · have fits : p.toNat < (line ++ [0]).length := by simp; omega
    simpa using (a.input p.toNat fits).trans (b.input p.toNat fits).symm


def reset (s : CPU.State) : CPU.State :=
  {(((s.put .X0 0).put .X25 0).put .X26 65536).put .X27 876 with
   pc := textpc%L.submitLine_40, equal := true, ge := true, signedLT := false}

variable {w : Spec.Workspace} {s : CPU.State} {line : List UInt8} {m t : MachineState}

theorem reset_get (s : CPU.State) (r : XReg)
    (keep : r ∉ [XReg.X0, .X25, .X26, .X27]) : (reset s).get r = s.get r := by
  change ((((s.put .X0 0).put .X25 0).put .X26 65536).put .X27 876).get r = _
  simp at keep
  simp [get_put, Ne.symm keep.1, Ne.symm keep.2.1, Ne.symm keep.2.2.1, Ne.symm keep.2.2.2]

theorem stored_reset (h : Stored w s) : Stored w (reset s) :=
  ⟨h.capacity, (reset_get _ _ (by decide)).trans h.current,
    by rw [reset_get _ _ (by decide)]; exact h.limit,
    h.listing.same rfl, h.idle.same rfl, h.typed, fun i k => (h.values i k).same rfl⟩

private theorem safe (h : Ready w s m) (line : List UInt8) :
    CPU.Safe ImageIndex.code.code.size (reset (CPU.submit s line)) := by
  constructor
  · rw [ImageIndex.size]
    change addressOK ImageIndex.codeSize textpc%L.submitLine_40 = true
    decide +kernel
  · rw [CPU.returnPC, reset_get _ _ (by decide), submit_get]
    exact h.rep.safe.lr
  · rw [CPU.returnPC, reset_get _ _ (by decide), submit_get]
    exact h.rep.safe.link
  · change (((((CPU.submit s line).put .X0 0).put .X25 0).put .X26 65536).put .X27 876).get .X25 = 0
    simp [get_put]
  · simp [reset, CPU.State.put, CPU.State.get] <;> decide +kernel

private theorem reset_vars {d : MachineData} (h : CPU.DataRep s d) (r : XReg) :
    ((Entry.frameFrom d 12).data.regs.getXReg r).toBitVec = (reset s).get r := by
  have a := (((h.put .X0 0).put .X25 0).put .X26 65536).put .X27 876
  have eq := a.vars r
  cases r <;> exact eq

theorem at_reset (h : Ready w s m) (ok : LineOK line) (sent : Transferred m line t) :
    Block.Represents (reset (CPU.submit s line)) (Entry.frameFrom t.data 12) := by
  have before := CPU.submit_represents h.rep.state line
  have keep := submit_transfers m ok
  have state : CPU.DataRep (CPU.submit s line) t.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r
      rw [sent.regs, ← keep.regs]
      exact before.data.vars r
    · intro a ha
      rw [same_memory sent keep rfl a ha]
      exact before.data.mem a ha
    · rw [sent.flags, ← keep.flags]; exact before.data.equal
    · rw [sent.flags, ← keep.flags]; exact before.data.ge
    · rw [sent.flags, ← keep.flags]; exact before.data.signedLT
  refine ⟨⟨rfl, reset_vars state, ?_, rfl, rfl, rfl⟩, h.safe line⟩
  intro p bound
  exact (Entry.frame_low _ p bound).trans (state.mem p bound)

theorem enter (h : Ready w s m) (ok : LineOK line) (sent : Transferred m line t) :
    Console.cycle .terminal Console.statementSlice (.running none t) =
    Console.cycle .terminal (Console.statementSlice - 11) (.running none (Entry.frameFrom t.data 12)) := by
  have bound := ok.bound
  unfold capacity at bound
  have base : m.data.regs.X25 = 0 := by
    have eq := (h.rep.state.data.vars .X25).trans h.rep.safe.base
    exact congrArg UInt64.ofBitVec eq
  obtain ⟨bs, mapped⟩ := h.slot
  apply Entry.prompt .terminal t sent.entry (by rw [sent.regs]; exact base)
    (by rw [sent.regs]; exact h.base) (by rw [sent.regs]; exact h.stack) (bytes := bs)
  · rw [sent.preserved _ _ (by change line.length < 65936; omega) (by decide)]
    exact mapped
  · rw [sent.preserved _ _ (by change line.length < 876; omega) (by decide)]
    have read := h.rep.state.data.mem 876 (by decide)
    have idle := h.stored.idle 0 (by decide)
    change s.mem[(876 : Word)]?.getD 0 = 0 at idle
    rw [idle] at read
    exact read

end Ready

end GWBasic.Proofs.Text
