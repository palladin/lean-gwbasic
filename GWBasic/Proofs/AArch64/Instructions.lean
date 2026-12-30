import GWBasic.Proofs.AArch64.Safety
import Std.Tactic.BVDecide

/-! Lean word and byte semantics for the subset used in the quotation.
A rule is tied to one Kraken instruction. Its proof checks the result
against Instr.interp and preserves valid fetches, returns and memory. -/

namespace GWBasic.AArch64.CPU

open GWBasic.AArch64.Machine

open Kraken.AArch64 (MachineData MachineState XReg StatusFlags Instr CondCode)

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The shared instruction subset uses only the low 64 KiB for memory.
Preserve the extended interpreter's stack, device base and upper memory
across any sequence of these instructions. -/
structure PreservesUpper (d u : MachineData) : Prop where
  stack : u.regs.SP = d.regs.SP
  base : u.regs.X26 = d.regs.X26
  memory : ∀ (a : Word) (n : Nat), 65536 ≤ a.toNat → a.toNat + n ≤ 262144 →
    Mem.loadBytes u.dmem a n = Mem.loadBytes d.dmem a n

theorem PreservesUpper.refl (d : MachineData) : PreservesUpper d d :=
  ⟨rfl, rfl, fun _ _ _ _ => rfl⟩

theorem PreservesUpper.trans {a b c} (ab : PreservesUpper a b) (bc : PreservesUpper b c) :
    PreservesUpper a c :=
  ⟨bc.stack.trans ab.stack, bc.base.trans ab.base, fun p n lo hi =>
    (bc.memory p n lo hi).trans (ab.memory p n lo hi)⟩

theorem PreservesUpper.assign (d : MachineData) (r : XReg) (v : Word) (ok : r ≠ .X26) :
    PreservesUpper d (CPU.assign d r v) := by
  refine ⟨?_, ?_, fun _ _ _ _ => rfl⟩
  · cases r <;> rfl
  · cases r <;> first | rfl | contradiction

theorem PreservesUpper.write (d : MachineData) (p : Word) (b : UInt8) :
    PreservesUpper d (transfer d p b) := by
  refine ⟨rfl, rfl, ?_⟩
  intro a n lo hi
  have := mask_lt p
  apply loadBytes_disjoint
  · simp only [List.length_singleton]; omega
  · omega
  · left; simp only [List.length_singleton]; omega

structure Rule (L : Kraken.Labels) (n i : Nat) (ins : Instr) where
  eval : State → State
  correct : ∀ (s : State) (d : MachineData), DataRep s d → Safe n s →
    n < 65536 → index s.pc = i →
    ∃ t, cpu L ⟨d, s.pc⟩ ins = .ok t ∧ Represents (eval s) t ∧
      PreservesUpper d t.data ∧ Safe n (eval s)

variable {L : Kraken.Labels} {n i : Nat} {ins : Instr}

def val (d : MachineData) (r : XReg) : Word := (d.regs.getXReg r).toBitVec

theorem DataRep.values {s d} (h : DataRep s d) : val d = s.get := funext h.vars

/-- Most instructions fall through and update a single register. -/
def writeReg (r : XReg) (value : (XReg → Word) → Word)
    (action : ∀ d p, cpu L ⟨d, p⟩ ins = .ok ⟨assign d r (value (val d)), p + 4⟩) :
    Option (Rule L n i ins) :=
  if ok : i + 1 < n ∧ ordinary r then
    some ⟨fun s => ({s with pc := s.pc + 4} : State).put r (value s.get), by
      intro s d hd hs bound hi
      subst i
      rw [action, hd.values]
      exact ⟨_, rfl, ⟨rfl, (hd.pc _).put _ _⟩,
        .assign d r _ ok.2.2.2.2.2.1, (hs.atPC (addressOK.next hs.pc bound ok.1)).put ok.2 _⟩⟩
  else none

private def flags (x y : Word) := StatusFlags.subs (w := 64) (x - y) x y

private theorem carry (x y : Word) : (flags x y).c = decide (y ≤ x) := by
  change ((x - y).unsigned == x.unsigned - y.unsigned) = _
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, BitVec.le_def]
  unfold BitVec.unsigned
  rw [BitVec.toNat_sub]
  have hx := x.isLt
  have hy := y.isLt
  omega

private theorem zero (x y : Word) : (flags x y).z = (x == y) := by
  change (x - y == 0#64) = (x == y)
  bv_decide

private theorem signedLT (x y : Word) :
    ((flags x y).n != (flags x y).v) = decide (x.toInt < y.toInt) := by
  change ((x-y).msb != ((x-y).toInt != x.toInt - y.toInt)) = _
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, Bool.eq_iff_iff,
    bne_iff_ne, BitVec.msb_eq_decide, decide_eq_true_eq]
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
  repeat' split
  all_goals omega

def compare (d : MachineData) (x y : Word) : MachineData :=
  { d with status := flags x y }

def cmp (a : XReg) (rhs : (XReg → Word) → Word)
    (action : ∀ d p, cpu L ⟨d, p⟩ ins = .ok ⟨compare d (val d a) (rhs (val d)), p + 4⟩) :
    Option (Rule L n i ins) :=
  if ok : i + 1 < n then
    some ⟨fun s => {s with
      pc := s.pc + 4
      equal := s.get a == rhs s.get
      ge := decide (rhs s.get ≤ s.get a)
      signedLT := decide ((s.get a).toInt < (rhs s.get).toInt)}, by
      intro s d hd hs bound hi
      subst i
      rw [action, hd.values]
      exact ⟨_, rfl, ⟨rfl, hd.vars, hd.mem, zero _ _, carry _ _, signedLT _ _⟩,
        ⟨rfl, rfl, fun _ _ _ _ => rfl⟩,
        addressOK.next hs.pc bound ok, hs.lr, hs.link, hs.base, hs.scratch⟩⟩
  else none

/-- The immediate of a non-shifted AArch64 arithmetic operation. -/
def imm (k : Int64) := BitVec.ofInt 64 k.toInt

/-- MOV X28, X30 is the only explicit write to the saved link. -/
def move (r a : XReg) (amount : Int64) :
    Option (Rule L n i ⟨.W64, .ORR_s r (.low .XZR _) ⟨a, amount, .LSL⟩⟩) :=
  if hz : amount = 0 then
    have action : ∀ d p, cpu L ⟨d, p⟩ ⟨.W64, .ORR_s r (.low .XZR _) ⟨a, amount, .LSL⟩⟩ =
        .ok ⟨assign d r (val d a), p + 4⟩ := by
      subst amount
      intro d p
      change @Except.ok String MachineState ⟨assign d r (0 ||| ((val d a).take 64 <<< (0 : Nat))), p + 4⟩ = _
      simp [BitVec.take]
    if ok : i + 1 < n ∧ r = .X28 ∧ a = .X30 then
      some ⟨fun s => ({s with pc := s.pc + 4} : State).put .X28 (s.get .X30), by
        intro s d hd hs bound hi
        subst i
        rw [action, hd.values, ok.2.1, ok.2.2]
        exact ⟨_, rfl, ⟨rfl, (hd.pc _).put _ _⟩,
          .assign d .X28 _ (by decide), (hs.atPC (addressOK.next hs.pc bound ok.1)).save⟩⟩
    else writeReg r (fun get => get a) action
  else none

private theorem truncate16 (x : Word) : BitVec.ofInt 64 (x.take 16).unsigned = mask x := by
  rw [← BitVec.toNat_inj]
  simp [BitVec.unsigned, BitVec.take, mask]
  rw [show (65535 : Nat) = 2^16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- At model base zero, ADD X27, X25, Wn, UXTH computes the low 16 bits. -/
def address (a : XReg) :
    Option (Rule L n i ⟨.W64, .ADD_e XReg.X27 XReg.X25
      (.ext ⟨⟨.W32, a⟩, ⟨.UXTH, .E0⟩⟩)⟩) :=
  if ok : i + 1 < n then
    some ⟨fun s => ({s with pc := s.pc + 4} : State).put .X27 (mask (s.get a)), by
      intro s d hd hs bound hi
      subst i
      refine ⟨⟨assign d .X27 (mask (s.get a)), s.pc + 4⟩, ?_, ⟨rfl, (hd.pc _).put _ _⟩,
        .assign d .X27 _ (by decide), (hs.atPC (addressOK.next hs.pc bound ok)).addr _⟩
      change @Except.ok String MachineState ⟨assign d .X27 ((val d .X25).take 64 +
        BitVec.ofInt 64 ((val d a).take 16).unsigned), s.pc + 4⟩ = _
      rw [truncate16, hd.values, hs.base]
      simp [BitVec.take]⟩
  else none

end GWBasic.AArch64.CPU
