import GWBasic.Session.Engine.Instructions
import GWBasic.Session.Engine.Run

namespace GWBasic.Session.Engine.Machine

open Kraken.AArch64 (MachineData MachineState)

variable {s : State} {t : MachineState}

theorem block_correct (h : Represents s t) (op : Op) :
    ∃ u, execute t (lower op) = .ok u ∧ Represents (eval s op) u := by
  rcases t with ⟨d, p⟩
  obtain ⟨rfl, data⟩ := h
  have v (x : Var) : val d x = s.get x := data.vars x
  have next := data.pc (s.pc + 8)
  cases op with
  | set r n =>
    rw [set]
    exact ⟨_, rfl, rfl, next.put _ _⟩
  | copy r a =>
    rw [copy, v]
    exact ⟨_, rfl, rfl, next.put _ _⟩
  | add r a b =>
    rw [add, v, v]
    exact ⟨_, rfl, rfl, next.put _ _⟩
  | sub r a b =>
    rw [sub, v, v]
    exact ⟨_, rfl, rfl, next.put _ _⟩
  | mul r a b =>
    rw [mul, v, v]
    exact ⟨_, rfl, rfl, next.put _ _⟩
  | div r a b =>
    rw [div, v, v]
    exact ⟨_, rfl, rfl, next.put _ _⟩
  | load r a =>
    have read : Mem.loadBytes d.dmem (mask (val d a)) 1 = some [s.read (s.get a)] := by
      rw [v]; exact data.mem _ (mask_lt _)
    rw [load _ _ _ _ _ read]
    exact ⟨_, rfl, rfl, (next.address _).put _ _⟩
  | store r a =>
    rw [store _ _ _ _ _ (data.mem _ (mask_lt _)), v, v]
    exact ⟨_, rfl, rfl, (next.address _).write _ _⟩
  | branch test a b dest =>
    rw [branch, v, v, eval]
    split <;> exact ⟨_, rfl, rfl, data.vars, data.mem⟩
  | jump dest =>
    rw [jump]
    exact ⟨_, rfl, rfl, data.pc _⟩
  | call dest =>
    rw [call]
    exact ⟨_, rfl, rfl, (data.put _ _).pc _⟩
  | ret r =>
    rw [lower, nop_first, ret, v]
    exact ⟨_, rfl, rfl, data.pc _⟩

theorem return_correct (h : Represents s t) :
    ∃ u, cpu t (wide (.RET Kraken.AArch64.XReg.X30)) = .ok u ∧
      Represents (eval s (.ret .lr)) u := by
  rcases t with ⟨d, p⟩
  have v : val d .lr = s.get .lr := h.data.vars _
  refine ⟨_, ret d p .lr, ?_, h.data.pc _⟩
  simp only [eval, v]

/-- Fetch in the indexed AArch64 image, execute a block, and return from
any device call. The safety premise rules out both an invalid fetch and
an invalid return. No machine fault can discharge the conclusion. -/
theorem transition_correct (g : Checked) (h : Represents s t) (hs : Safe g.code.size s) :
    ∃ e s' t', Engine.transition g.code s = .ok (e, s') ∧
      transition (assemble g.code) t = .ok (e, t') ∧
      Represents s' t' ∧ Safe g.code.size s' := by
  obtain ⟨op, fetch, valid⟩ := g.fetch hs
  obtain ⟨u, acted, rep⟩ := block_correct h op
  have safe := hs.eval g.bounds.2 op valid
  have read : Engine.step g.code s = .ok (eval s op) := by
    simp [Engine.step, fetch]; rfl
  have machine : step (assemble g.code) t = .ok u := by
    simpa [step, assemble, h.pc, Array.getElem?_map, fetch] using acted
  have out : u.data.regs.X0.toUInt8 = byte ((eval s op).get .out) := by
    rw [← rep.data.vars]
    rfl
  unfold resumePort at safe
  cases eq : port? (eval s op).pc with
  | none =>
    rw [eq] at safe
    refine ⟨.internal, _, _, ?_, ?_, rep, safe⟩
    · simp [Engine.transition, read, eq, bind, Except.bind]; rfl
    · simp [transition, machine, rep.pc, eq, bind, Except.bind]; rfl
  | some p =>
    rw [eq] at safe
    obtain ⟨v, ret, rep'⟩ := return_correct rep
    refine ⟨event p (byte ((eval s op).get .out)), _, v, ?_, ?_, rep', safe⟩
    · simp [Engine.transition, read, eq, bind, Except.bind]; rfl
    · simp [transition, machine, rep.pc, eq, ret, out, bind, Except.bind]; rfl

end GWBasic.Session.Engine.Machine
