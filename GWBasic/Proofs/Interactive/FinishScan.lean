import GWBasic.Proofs.Interactive.ScanDispatch
import GWBasic.Proofs.Interactive.Spaces

/-! Terminate the token stream and select direct mode or a numbered
edit. Leading spaces are skipped only by the statement cursor. The
staged record still contains all the token bytes. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

verify_pc 4040 .. 4092

theorem skip_token_spaces : Spaces 4056 4080 := by
  space_loop at4056 at4060 at4064 at4068 at4072 at4076

structure Staged (w : Spec.Workspace) (n : Nat) (out : List UInt8)
    (s : CPU.State) : Prop extends Context w n s where
  size : out.length ≤ 9 * capacity
  buffer : bytesAt s 61440 (out ++ [0])
  finish : s.get .X3 = .ofNat 64 (61440 + out.length)

structure Ready (w : Spec.Workspace) (n : Nat) (out : List UInt8)
    (s : CPU.State) : Prop extends Staged w n out s where
  cursor : s.get .X4 = .ofNat 64 (61440 + leading out)
  first : s.get .X1 = CPU.widen ((afterSpaces out).headD 0)

def entry (n : Nat) : Int64 := if n = 65535 then 4096 else 5220

variable {s : CPU.State} {w : Spec.Workspace} {n i : Nat} {target : Bool}
  {out : List UInt8}

private theorem terminate (h : Tape w n i [] out target s) (gas : Nat) :
    ∃ t, Staged w n out t ∧ t.get .X4 = 61440 ∧
      exec (gas + 4) 4040 s = exec gas 4056 t := by
  let a := BitVec.ofNat 64 (61440 + out.length)
  let t := (((s.put .X1 0).put .X27 a).write a 0).put .X4 61440
  have work := h.stored.scratch h.room (.inr (by omega)) 0
  have limit : t.get .X11 = .ofNat 64 (1024 + Spec.used w.lines) := by
    simp [t, get_put, get_write, h.limit]
  refine ⟨t, ⟨⟨transfer work rfl ?_ limit, limit, ?_, ?_, ?_⟩,
    by simpa using h.space, h.staged.push h.room 0, ?_⟩, ?_, ?_⟩
  all_goals try solve | simp [t, get_put, get_write, h.dest, h.direct, h.column, h.number]
  rw [more (at4040 _), more (at4044 _), get_put, ite_eq_right (by decide), h.dest,
    small_mask h.room, more (at4048 _), get_put, ite_eq_left rfl,
    get_put, ite_eq_right (by decide), get_put, ite_eq_left rfl, more (at4052 _)]
  rfl

private theorem position (h : Staged w n out s) (atStart : s.get .X4 = 61440) (gas : Nat) :
    ∃ t, Ready w n out t ∧ exec (gas + 4 + leading out * 6) 4056 s = exec gas 4080 t := by
  have bound := h.size
  unfold capacity at bound
  obtain ⟨t, mem, kept, idx, byte, run⟩ :=
    skip_token_spaces.run gas (by omega) h.buffer atStart
  refine ⟨t, ⟨⟨h.toContext.keep mem ?_, h.size, h.buffer.same mem,
    (kept _ (by decide)).trans h.finish⟩, idx, byte⟩, run⟩
  intro r hr
  apply kept
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem selectMode (h : Ready w n out s) (line : n ≤ 65535) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Ready w n out t ∧
      exec (gas + 4) 4080 s = exec g (entry n) t := by
  let t := compared (s.put .X0 65535) .X7 65535
  have ready : Ready w n out t := by
    refine ⟨⟨h.toContext.keep rfl ?_, h.size, h.buffer, ?_⟩, ?_, ?_⟩
    · intro r hr
      have ne : XReg.X0 ≠ r := fun eq => by subst r; revert hr; decide
      simp only [t, get_compared, get_put, ite_eq_right ne]
    all_goals simp [t, get_compared, get_put, h.finish, h.cursor, h.first]
  have yes : t.equal = true ↔ n = 65535 := by
    change ((s.put .X0 65535).get .X7 == 65535) = true ↔ _
    rw [get_put, ite_eq_right (by decide), beq_iff_eq, h.number,
      ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    change n % 2^64 = 65535 ↔ _
    omega
  rw [more (at4080 _), more (at4084 _), BitVec.shiftLeft_zero, get_put,
    ite_eq_left rfl, more (at4088 _)]
  change ∃ g u, _ ∧ Ready _ _ _ u ∧ exec (gas+1) (if !t.equal then 5220 else 4092) t = _
  by_cases direct : n = 65535
  · refine ⟨gas, t, Nat.le_refl _, ready, ?_⟩
    rw [yes.mpr direct, ite_eq_right (by decide), more (at4092 _), entry, ite_eq_left direct]
  · have off : (!t.equal) = true := by simp [← Bool.not_eq_true, yes, direct]
    exact ⟨gas+1, t, Nat.le_succ _, ready, by rw [ite_eq_left off, entry, ite_eq_right direct]⟩

theorem finish (h : Tape w n i [] out target s) (line : n ≤ 65535)
    {gas : Nat} (enough : 12 + leading out * 6 ≤ gas) :
    ∃ g t, gas ≤ g + 12 + leading out * 6 ∧ Ready w n out t ∧
      exec gas 4040 s = exec g (entry n) t := by
  obtain ⟨k, rfl⟩ : ∃ k, gas = k + 4 + 4 + leading out * 6 + 4 :=
    ⟨gas - (12 + leading out * 6), by omega⟩
  obtain ⟨t, staged, cursor, init⟩ := terminate h (k + 4 + 4 + leading out * 6)
  obtain ⟨u, ready, skip⟩ := position staged cursor (k + 4)
  obtain ⟨g, v, room, done, select⟩ := selectMode ready line k
  exact ⟨g, v, by omega, done, init.trans (skip.trans select)⟩

end GWBasic.Proofs.Interactive.Entry.Scan
