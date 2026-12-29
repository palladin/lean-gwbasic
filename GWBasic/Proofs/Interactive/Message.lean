import GWBasic.Proofs.Interactive.Frame

/-! A sequence of immediate loads and calls to device_put produces
a sequence of writeByte requests, one per call, and returns to the
instruction just after the last BL. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

set_option maxRecDepth 32000
set_option maxHeartbeats 1500000

inductive Message : Int64 → Int64 → List UInt8 → Prop where
  | done {pc} : Message pc pc []
  | byte {pc dst b bs}
      (load : ∀ s, atInstruction pc s =
        .ok (.internal, located (pc + 4) (s.put .X0 (CPU.widen b))))
      (bl : ∀ s, atInstruction (pc + 4) s =
        .ok (.internal, located pc%L.device_put (s.put .X30 (pc + 8).toUInt64.toBitVec)))
      (more : Message (pc + 8) dst bs) :
      Message pc dst (b :: bs)

theorem Message.append {a b c xs ys} (left : Message a b xs) (right : Message b c ys) :
    Message a c (xs ++ ys) := by
  induction left with
  | done => exact right
  | byte load bl _ ih => exact .byte load bl (ih right)

theorem device_put (s : CPU.State) (gas : Nat) :
    exec (gas + 1) pc%L.device_put s =
      .impure (.writeByte (CPU.byte (s.get .X0))) fun _ =>
        exec gas (CPU.returnPC s .X30) s := by
  have act : atInstruction pc%L.device_put s =
      .ok (.write (CPU.byte (s.get .X0)), located (CPU.returnPC s .X30) s) := by
    rw [fetch pc%L.device_put (by decide)]
    rfl
  unfold atInstruction at act
  rw [exec, segment, advance]
  unfold located at *
  rw [act]
  rfl

theorem Message.frame {pc dst bs} (msg : Message pc dst bs) (s : CPU.State) (gas : Nat) :
    ∃ t, Frame s t [.X0, .X30] ∧
      exec (gas + 3 * bs.length) pc s = output bs (exec gas dst t) := by
  induction msg generalizing s with
  | done => exact ⟨_, Frame.refl, rfl⟩
  | @byte pc dst b bs load bl _ ih =>
    let t := (s.put .X0 (CPU.widen b)).put .X30 (pc + 8).toUInt64.toBitVec
    have ht : Frame s t [.X0, .X30] := (Frame.refl.put (by decide)).put (by decide)
    have addr : CPU.returnPC t .X30 = pc + 8 := by
      rw [CPU.returnPC, show t.get .X30 = (pc + 8).toUInt64.toBitVec by
        unfold t; rw [get_put, ite_eq_left rfl]]
    have char : CPU.byte (t.get .X0) = b := by
      simp [t, get_put, CPU.byte, CPU.widen]
    obtain ⟨u, hu, tail⟩ := ih t
    refine ⟨u, ht.trans hu, ?_⟩
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, more (load _), more (bl _), device_put,
      char, addr, tail]
    rfl

theorem Message.run {pc dst bs} (msg : Message pc dst bs) {w n} {s : CPU.State}
    (h : Context w n s) (gas : Nat) :
    ∃ t, Context w n t ∧ t.get .X28 = s.get .X28 ∧
      exec (gas + 3 * bs.length) pc s = output bs (exec gas dst t) := by
  obtain ⟨t, fr, run⟩ := msg.frame s gas
  refine ⟨t, h.keep fr.mem ?_, fr.reg _ (by decide), run⟩
  intro r hr
  have n0 : r ≠ .X0 := by rintro rfl; revert hr; decide
  have n30 : r ≠ .X30 := by rintro rfl; revert hr; decide
  exact fr.reg r (by simp [n0, n30])

macro "emit_bytes" : tactic => `(tactic| set_option maxRecDepth 32000 in (
  repeat' (
    apply Message.byte
    · intro s; refine Eq.trans (fetch _ ?_ _) ?_ <;> first | decide | rfl
    · intro s
      refine Eq.trans (fetch _ ?_ _) ?_
      · decide
      exact call _ (target "device_put" pc%L.device_put (by decide)) (by decide))
  exact Message.done))

theorem crlf : Message pc%L.newline_4 pc%L.newline_20 [13, 10] := by emit_bytes

theorem ok_message : Message pc%L.ok_8 pc%L.ok_40 [79, 107, 13, 10] := by emit_bytes

theorem syntax_message : Message pc%L.syntax_8 pc%L.syntax_104 "Syntax error".toUTF8.data.toList := by emit_bytes

end GWBasic.Proofs.Interactive.Entry
