import GWBasic.Proofs.Text.Expression.Registers

/-! Account for the allocator's ten instructions including the
capacity check, length initialization and return through X30. -/

namespace GWBasic.Proofs.Text.Expression.Temps

open Core AArch64 Interactive
open Interactive.Entry (located)
open Kraken.AArch64 (MachineData MachineState XReg)
open High (Mapped HasByte writeByte)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e f : MachineData}
  {i p q : Word} {n a gas : Nat} {b : UInt8} {pc dst : Int64}

open Interactive.Entry (Frame get_put compared compared_ge)
open ImageIndex (pollPC)

abbrev changes : List XReg := [.X17,.X0,.X16,.X15]

def ptr (n : Nat) : Word := 73728 + (BitVec.ofNat 64 n <<< 8)

theorem position (h : n < 256) : (ptr n).toNat = start n := by
  rw [ptr,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  change (73728 + (n % 2^64)*256 % 2^64) % 2^64 = 73728 + n*256
  omega

theorem counter (h : At n textpc%L.temporary s m) (small : n < 256) (gas : Nat) :
    ∃ t b, Frame s t changes ∧ At (n+1) textpc%L.temporary_20 t b ∧
      t.get .X17 = .ofNat 64 n ∧ Kept n m.data b.data ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  let a := s.put .X17 (.ofNat 64 n)
  let c := compared a .X17 256
  let t := c.put .X0 (c.get .X17 + 1)
  have fr : Frame s t changes := ((Frame.refl.put (by decide)).cmp).put (by decide)
  have idx : a.get .X17 = .ofNat 64 n := by simp [a,get_put]
  have fit : c.ge ≠ true := by
    unfold c
    rw [ne_eq,compared_ge,decide_eq_true_eq,idx,BitVec.le_def,BitVec.toNat_ofNat]
    change ¬256 ≤ n % 2^64
    omega
  have val : t.get .X0 = .ofNat 64 (n+1) := by
    unfold t
    rw [get_put,ite_eq_left rfl,show c.get .X17 = .ofNat 64 n from idx,BitVec.ofNat_add];rfl
  obtain ⟨b,h1,k1,x1⟩ := h.assign (load h.area) (gas+4)
  obtain ⟨u,h2,k2,x2⟩ := h1.step (textstep%L.temporary_4 a) (gas+3)
  obtain ⟨v,h3,k3,x3⟩ := h2.step (textstep%L.temporary_8 c) (gas+2)
  rw [ite_eq_right fit] at h3
  obtain ⟨y,h4,k4,x4⟩ := h3.step (textstep%L.temporary_12 c) (gas+1)
  obtain ⟨z,h5,k5,x5⟩ := h4.increment val gas
  exact ⟨t,z,fr,h5,by simp [t,c,Interactive.Entry.get_compared,idx,get_put],
    (Kept.upper (((k1.trans k2).trans k3).trans k4)).trans k5,
    x1.trans (x2.trans (x3.trans (x4.trans x5)))⟩

theorem pointer (h : At (n+1) textpc%L.temporary_20 s m) (idx : s.get .X17 = .ofNat 64 n)
    (gas : Nat) :
    ∃ t b, Frame s t [.X16,.X15] ∧ At (n+1) textpc%L.temporary_32 t b ∧
      t.get .X16 = ptr n ∧ t.get .X15 = 1 ∧ CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  let a := s.put .X16 73728
  let c := a.put .X16 (a.get .X16 + (a.get .X17 <<< 8))
  let t := c.put .X15 1
  have fr : Frame s t [.X16,.X15] := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  obtain ⟨b,h1,k1,x1⟩ := h.assign (base h.area.base) (gas+2)
  obtain ⟨u,h2,k2,x2⟩ := h1.step (textstep%L.temporary_24 a) (gas+1)
  obtain ⟨v,h3,k3,x3⟩ := h2.step (textstep%L.temporary_28 c) gas
  exact ⟨t,v,fr,h3,by simp [ptr,t,c,a,get_put,idx],by simp [t,get_put],
    (k1.trans k2).trans k3,x1.trans (x2.trans x3)⟩

theorem init (h : At (n+1) textpc%L.temporary_32 s m) (small : n < 256)
    (val : s.get .X16 = ptr n) (gas : Nat) :
    ∃ u, At (n+1) (CPU.returnPC s .X30) s u ∧ HasByte u.data (ptr n) 0 ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have lo : start n ≤ (ptr n).toNat := Nat.le_of_eq (position small).symm
  have hi : (ptr n).toNat < 139264 := by rw [position small,start];omega
  have slot := h.area.mapped (ptr n) (by unfold start at lo;omega) hi
  have addr : CPU.val m.data .X16 = ptr n := (h.rep.state.data.vars .X16).trans val
  obtain ⟨next,kept,one⟩ := h.save lo hi (clear slot addr) (gas+1)
  obtain ⟨b,done,last,two⟩ := next.step (textstep%L.temporary_36 s) gas
  refine ⟨b,done,?_,kept.trans (.upper last),one.trans two⟩
  exact (last.memory _ _ (by unfold start at lo;omega) (by omega)).trans (High.getByte ..)

theorem allocate (h : At n textpc%L.temporary s m) (small : n < 256) (gas : Nat) :
    ∃ t b, Frame s t changes ∧ At (n+1) (CPU.returnPC s .X30) t b ∧
      t.get .X17 = .ofNat 64 n ∧ t.get .X16 = ptr n ∧ t.get .X15 = 1 ∧
      HasByte b.data (ptr n) 0 ∧ Kept n m.data b.data ∧
      Console.cycle .terminal (gas+10) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨t,b,fr,after,idx,k1,one⟩ := counter h small (gas+5)
  obtain ⟨v,u,fr',ready,ptr,tag,k2,two⟩ := pointer after idx (gas+2)
  obtain ⟨w,ret,len,k3,three⟩ := init ready small ptr gas
  have both := fr.trans (fr'.weaken (by decide))
  rw [CPU.returnPC,both.reg _ (by decide)] at ret
  exact ⟨v,w,both,ret,(fr'.reg _ (by decide)).trans idx,ptr,tag,len,
    (k1.trans (.upper k2)).trans k3,one.trans (two.trans three)⟩

end GWBasic.Proofs.Text.Expression.Temps
