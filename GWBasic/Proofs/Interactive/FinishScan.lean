import GWBasic.Proofs.Interactive.ScanDispatch
import GWBasic.Proofs.Interactive.Spaces

/-! Terminate the token stream and select direct mode or a numbered
edit. Leading spaces are skipped only by the statement cursor. The
staged record still contains all the token bytes. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

structure Staged (w : Spec.Workspace) (n : Nat) (out : List UInt8)
    (s : CPU.State) : Prop extends Context w n s where
  size : out.length ≤ 9 * capacity
  buffer : bytesAt s 61440 (out ++ [0])
  finish : s.get .X3 = .ofNat 64 (61440 + out.length)

structure Ready (w : Spec.Workspace) (n : Nat) (out : List UInt8)
    (s : CPU.State) : Prop extends Staged w n out s where
  cursor : s.get .X4 = .ofNat 64 (61440 + leading out)
  first : s.get .X1 = CPU.widen ((afterSpaces out).headD 0)

namespace Select

def region : Text.Block.Region where
  cut pc := pc == textpc%L.edit || pc == textpc%L.statement

noncomputable def exec := Text.Block.exec region

theorem more {gas pc dst s t}
    (h : Text.Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == Text.ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Text.Block.more h inside (fun _ impossible => False.elim impossible)

end Select

both_images_in Select

verify_pc L.scanned .. L.selectMode_12

theorem skip_token_spaces : SpaceLoop exec pc%L.skipTokenSpace pc%L.selectMode := by
  space_steps more step%L.skipTokenSpace step%L.skipTokenSpace_4 step%L.skipTokenSpace_8 step%L.skipTokenSpace_12 step%L.skipTokenSpace_16 step%L.skipTokenSpace_20

def entry (n : Nat) : Int64 := if n = 65535 then pc%L.statement else pc%L.edit

variable {s : CPU.State} {w : Spec.Workspace} {n i : Nat} {target : Bool}
  {out : List UInt8}

private theorem terminate (h : Tape (command w) n i [] out target s) (size : out.length ≤ 1275) (gas : Nat) :
    ∃ t, Staged w n out t ∧ t.get .X4 = 61440 ∧
      t.mem = (s.write (.ofNat 64 (61440 + out.length)) 0).mem ∧
      exec (gas + 4) pc%L.terminateScan s = exec gas pc%L.skipTokenSpace t := by
  let a := BitVec.ofNat 64 (61440 + out.length)
  let t := (((s.put .X1 0).put .X27 a).write a 0).put .X4 61440
  have work := h.stored.scratch h.room (.inr (by omega)) 0
  have limit : t.get .X11 = .ofNat 64 (1024 + Spec.used w.lines) := by
    simp [t, get_put, get_write, h.limit, command]
  refine ⟨t, ⟨⟨transfer work rfl ?_ limit, limit, ?_, ?_, ?_,
    (h.protectedBytes.write (b := 0) (by change 878 ≤ 65536; decide) h.room (.inr (by change 878 ≤ _; omega))).same rfl⟩,
    Nat.le_trans size (by decide), h.staged.push h.room 0, ?_⟩, ?_, rfl, ?_⟩
  all_goals try solve | simp [t, get_put, get_write, h.dest, h.direct, command, h.column, h.number]
  rw [more (step%L.terminateScan _), more (step%L.terminateScan_4 _), get_put, ite_eq_right (by decide), h.dest,
    small_mask h.room, more (step%L.terminateScan_8 _), get_put, ite_eq_left rfl,
    get_put, ite_eq_right (by decide), get_put, ite_eq_left rfl, more (step%L.terminateScan_12 _)]
  rfl

private theorem position (h : Staged w n out s) (atStart : s.get .X4 = 61440) (gas : Nat) :
    ∃ t, Ready w n out t ∧ t.mem = s.mem ∧ exec (gas + 4 + leading out * 6) pc%L.skipTokenSpace s = exec gas pc%L.selectMode t := by
  have bound := h.size
  unfold capacity at bound
  obtain ⟨t, mem, kept, idx, byte, run⟩ :=
    skip_token_spaces.run gas (by omega) h.buffer atStart
  refine ⟨t, ⟨⟨h.toContext.keep mem ?_, h.size, h.buffer.same mem,
    (kept _ (by decide)).trans h.finish⟩, idx, byte⟩, mem, run⟩
  intro r hr
  apply kept
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem selectMode (h : Ready w n out s) (line : n ≤ 65535) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Ready w n out t ∧ t.mem = s.mem ∧
      exec (gas + 4) pc%L.selectMode s = exec g (entry n) t := by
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
  rw [more (step%L.selectMode _), more (step%L.selectMode_4 _), BitVec.shiftLeft_zero, get_put,
    ite_eq_left rfl, more (step%L.selectMode_8 _)]
  change ∃ g u, _ ∧ Ready _ _ _ u ∧ u.mem = s.mem ∧ exec (gas+1) (if !t.equal then pc%L.edit else pc%L.selectMode_12) t = _
  by_cases direct : n = 65535
  · refine ⟨gas, t, Nat.le_refl _, ready, rfl, ?_⟩
    rw [yes.mpr direct, ite_eq_right (by decide), more (step%L.selectMode_12 _), entry, ite_eq_left direct]
  · have off : (!t.equal) = true := by simp [← Bool.not_eq_true, yes, direct]
    exact ⟨gas+1, t, Nat.le_succ _, ready, rfl, by rw [ite_eq_left off, entry, ite_eq_right direct]⟩

theorem finish (h : Tape (command w) n i [] out target s) (size : out.length ≤ 1275) (line : n ≤ 65535)
    {gas : Nat} (enough : 15 + leading out * 6 ≤ gas) :
    ∃ g t, gas ≤ g + 15 + leading out * 6 ∧ Ready w n out t ∧
      t.mem = (s.write (.ofNat 64 (61440 + out.length)) 0).mem ∧
      exec gas pc%L.scanned s = exec g (entry n) t := by
  obtain ⟨k, rfl⟩ : ∃ k, gas = k + 4 + 4 + leading out * 6 + 4 + 3 :=
    ⟨gas - (15 + leading out * 6), by omega⟩
  let a := s.put .X0 63240
  let v := compared a .X3 63240
  have ordinary : v.ge = false := by
    change decide (63240#64 ≤ a.get .X3) = false
    rw [show a.get .X3 = s.get .X3 by simp [a, get_put], h.dest]
    simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]
    omega
  rw [more (step%L.scanned _), more (step%L.scanned_4 _), get_put, ite_eq_left rfl,
    more (step%L.scanned_8 _), BitVec.shiftLeft_zero, ordinary, ite_eq_right (by decide)]
  obtain ⟨t, staged, cursor, written, init⟩ := terminate ((h.put .X0 63240).cmp .X3 63240) size (k + 4 + 4 + leading out * 6)
  obtain ⟨u, ready, kept, skip⟩ := position staged cursor (k + 4)
  obtain ⟨g, v, room, done, mem, select⟩ := selectMode ready line k
  exact ⟨g, v, by omega, done, mem.trans (kept.trans written), init.trans (skip.trans select)⟩

end_images

/-- Fuel reserved for execution after scanning a maximal line. -/
def remaining := Trim.budget - (4 + 3072 * capacity + 15 + 6 * (9 * capacity))

end GWBasic.Proofs.Interactive.Entry.Scan
