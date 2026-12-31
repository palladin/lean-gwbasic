import GWBasic.Proofs.Text.Expression.Top

namespace GWBasic.Proofs.Text.Expression.Calls

open Core AArch64 Interactive
open Kraken.AArch64 (MachineData MachineState XReg)
open Temps (Area)

variable {s : CPU.State} {m u : MachineState} {d e f : MachineData} {p q off n cap : Nat}
  {pc dst : Int64} {x y : Word} {a b : XReg}

/-! The physical call stack grows downwards. A callee can change its own slots while older frames and the BASIC workspace remain available. -/

def addr (p : Nat) : Word := .ofNat 64 p

structure Space (d : MachineData) (p : Nat) : Prop where
  pointer : d.regs.SP.toBitVec = addr p
  lower : 196608 ≤ p
  upper : p ≤ 262144
  aligned : p % 16 = 0
  mapped : ∀ i : Word, 196608 ≤ i.toNat → i.toNat < 262144 → High.Mapped d i

structure Preserved (cap : Nat) (d e : MachineData) : Prop where
  base : e.regs.X26 = d.regs.X26
  memory : ∀ (i : Word) (k : Nat), 65536 ≤ i.toNat → i.toNat+k ≤ 262144 →
    (i.toNat+k ≤ 196608 ∨ cap ≤ i.toNat) →
    Mem.loadBytes e.dmem i k = Mem.loadBytes d.dmem i k

def Slot (d : MachineData) (p : Nat) (v : Word) : Prop :=
  Mem.loadBytes d.dmem (addr p) 8 = some (v.toBytes 8)

theorem Preserved.fields (h : Preserved cap d e) : Caller.Fields d e :=
  fun i j lo hi => h.memory i j (by omega) (by omega) (.inl (by omega))

theorem Preserved.upper (h : CPU.PreservesUpper d e) : Preserved cap d e :=
  ⟨h.base,fun i k lo hi _ => h.memory i k lo hi⟩

theorem Preserved.trans (h : Preserved cap d e) (j : Preserved cap e f) : Preserved cap d f :=
  ⟨j.base.trans h.base,fun i k lo hi hh => (j.memory i k lo hi hh).trans (h.memory i k lo hi hh)⟩

theorem Preserved.area (h : Preserved cap d e) (before : Area d n) : Area e n := by
  refine ⟨h.base.trans before.base,(h.memory _ _ (by decide) (by decide) (.inl (by decide))).trans before.count,?_⟩
  intro i lo hi
  obtain ⟨v,hv⟩ := before.mapped i lo hi
  exact ⟨_,(h.memory i 1 (by omega) (by omega) (.inl (by omega))).trans hv⟩

theorem Space.live {w env shadow loc lines r' last st xs}
    (h : Top w env shadow r' loc lines last dst st n xs pc s m) : Space m.data st.sp := by
  have ht := h.stack.native
  refine ⟨by rw [h.active.here.stack];rfl,ht.lower,ht.upper,ht.aligned,?_⟩
  intro i lo hi
  exact h.active.saved.persistent.mapped i (by unfold StableRange;omega)

theorem Space.keep (h : Space d p) (j : CPU.PreservesUpper d e) : Space e p := by
  refine ⟨by rw [j.stack,h.pointer],h.lower,h.upper,h.aligned,?_⟩
  intro i lo hi
  obtain ⟨v,hv⟩ := h.mapped i lo hi
  exact ⟨_,(j.memory i 1 (by omega) (by omega)).trans hv⟩

theorem Space.word (h : Space d p) (l : p ≤ q) (u : q+8 ≤ 262144) : Zero.Mapped d (addr q) := by
  apply Zero.mapped
  intro i hi
  have := h.lower
  apply h.mapped <;> simp only [addr,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

theorem Slot.keep (h : Slot d q x) (hi : q+8 ≤ 262144) (j : CPU.PreservesUpper d e)
    (lo : 65536 ≤ q := by omega) : Slot e q x :=
  (j.memory _ _ (by simp only [addr,BitVec.toNat_ofNat];omega)
    (by simp only [addr,BitVec.toNat_ofNat];omega)).trans h

theorem Slot.after (h : Slot d q x) (hi : q+8 ≤ 262144) (away : p+8 ≤ q ∨ q+8 ≤ p)
    (y : Word) (lim : p+8 ≤ 262144 := by omega) : Slot (High.write d (addr p) y) q x := by
  unfold Slot
  rw [High.other] <;> first | exact h | simp only [addr,BitVec.toNat_ofNat]; omega

theorem Space.write (h : Space d p) (q : Nat) (x : Word) : Space (High.write d (addr q) x) p :=
  ⟨h.pointer,h.lower,h.upper,h.aligned,fun i lo hi => High.single (h.mapped i lo hi) _ _⟩

theorem Preserved.write (x : Word) (lo : 196608 ≤ q) (hi : q+8 ≤ cap) (bound : cap ≤ 262144) :
    Preserved cap d (High.write d (addr q) x) := by
  refine ⟨rfl,?_⟩
  intro i k a b c
  apply High.other <;> try simp only [addr,BitVec.toNat_ofNat]
  all_goals omega

/-! Reduce Kraken's aligned stack addresses to offsets in the current call frame. -/

open Kraken.AArch64 (AddrExpr Effects)

def atSP (off : Nat) : AddrExpr := ⟨.SP,.imm ⟨.int64 (.ofNat off),none⟩⟩

theorem Space.check (h : Space d p) (off : Nat) (k : Unit → Effects) :
    (atSP off).checkSPAlignment d k = k () := by
  have align : ¬ (d.regs.SP.toBitVec.take 64 % 16#64 != 0#64) = true := by
    rw [bne_iff_ne]
    intro contra
    apply contra
    rw [←BitVec.toNat_inj,BitVec.toNat_umod]
    have := h.upper
    have := h.aligned
    simp [BitVec.take,h.pointer,addr,Nat.mod_eq_of_lt (by omega : p < 2^64),h.aligned]
  change (if d.regs.SP.toBitVec.take 64 % 16#64 != 0#64 then _ else _) = _
  rw [ite_eq_right align]

theorem Space.offset (h : Space d p) (lo : off < 2^63) :
    BitVec.ofInt 64 ((d.regs.SP.toBitVec.take 64).signed + (Int64.ofNat off).toInt) =
      addr (p+off) := by
  rw [BitVec.signed,BitVec.ofInt_add,BitVec.ofInt_toInt]
  have ok : (Int64.ofNat off).toInt = off := by
    change (BitVec.ofNat 64 off).toInt = _
    rw [← BitVec.ofInt_natCast,BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  simp [BitVec.take,h.pointer,ok,addr,BitVec.ofNat_add]

theorem Space.effective (h : Space d p) (lo : off < 2^63) (ls : Kraken.Labels) (z : Std.Rco Int64) :
    @AddrExpr.eval ls (atSP off) d z = (addr (p+off),d) := by
  exact congrArg (fun v => (v,d)) (h.offset lo)

theorem load {i : Word} (h : Mem.loadBytes d.dmem i 8 = some (x.toBytes 8))
    (k : Word → MachineData → Effects) :
    Kraken.Effects.run 0 (d.load i .W64 k) = Kraken.Effects.run 0 (k x d) := by
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [h]
  dsimp only
  have decode (v : Word) : BitVec.ofBytes 64 (v.toBytes 8) = v :=
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl v
  split <;> rw [decode] <;> rfl

end GWBasic.Proofs.Text.Expression.Calls
