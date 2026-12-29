import GWBasic.Proofs.Interactive.Listing.Render
import GWBasic.Proofs.Interactive.Packed.ReadFloat
import GWBasic.Proofs.Interactive.Format.Put

/-! A numeric token consists of its tag followed by exactly one packed
value. The shared reader returns the address of the following token. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)
open Spec (Keyword Token)
open Display (Printable)
open Store (tag CodeOK)

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

variable {v : Spec.Value} {reserve : Nat}

variable {cap : Nat}

theorem Buffer.payload (h : Buffer stop (.numeric v :: xs) m cap) :
    let i := address stop (.numeric v :: xs)+1
    i+Packed.bytes v.kind = address stop xs ∧ i+Packed.bytes v.kind ≤ 65536 ∧
      bytesAt m i (valueBytes v) := by
  have eq : tokenBytes (.numeric v) = tag (.numeric v) :: valueBytes v := by cases v <;> rfl
  have step := h.step
  rw [eq, List.length_cons, Packed.size] at step
  have b := h.bytes
  rw [packed, List.flatMap_cons, eq, List.cons_append, List.cons_append,
    List.append_assoc, bytesAt.cons, bytesAt.append] at b
  have hi := h.hi
  have le : address stop xs ≤ stop := Nat.sub_le _ _
  exact ⟨by omega, by omega, b.2.1⟩

theorem Buffer.readCall (h : Buffer stop (.numeric v :: xs) m cap)
    (len : m.get .X15 = Packed.width v.kind)
    (pos : m.get .X19 = .ofNat 64 (address stop (.numeric v :: xs)+1))
    (pc : Int64) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+57) pc%L.readPacked (m.put .X30 pc.toUInt64.toBitVec) = segment g pc t ∧
      Frame m t (.X30 :: Packed.loadRegs) ∧ t.get .X19 = .ofNat 64 (address stop xs) ∧
      Packed.Holds t v := by
  obtain ⟨step, fits, buf⟩ := h.payload
  obtain ⟨g, t, lo, run, fr, idx, val⟩ := Packed.readCall gas pc fits len pos buf
  rw [step] at idx
  exact ⟨g, t, lo, run, fr, idx, val⟩

namespace Listing

verify_pc L.listInteger .. L.listInteger_24

theorem integer {n : Int16} (buf : Buffer stop (.numeric (.integer n) :: xs) m)
    (small : n.toUInt16.toNat < 32768)
    (pos : m.get .X4 = .ofNat 64 (address stop (.numeric (.integer n) :: xs)+1))
    (budget : reserve + 140 ≤ gas) :
    Written m xs stop reserve (toString n.toInt.natAbs) (segment gas pc%L.listInteger m) := by
  obtain ⟨j, rfl⟩ : ∃ k, gas = k+57+3 := ⟨gas-60, by omega⟩
  let a := (m.put .X15 2).put .X19 (m.get .X4)
  have fa : Frame m a [.X15,.X19] := by unfold a; keep_registers
  obtain ⟨g, u, fuel, run, fr, idx, value⟩ := (buf.keep fa.mem).readCall
    (by simp [a, get_put]; rfl) (by simp [a, get_put, pos]) pc%L.listInteger_12 j
  have pre : segment (j+57+3) pc%L.listInteger m = segment g pc%L.listInteger_12 u := by
    segment_pc L.listInteger .. L.listInteger_8
    simp only [get_put, show XReg.X15 ≠ .X4 by decide, ite_false]
    exact run
  have le : n.toInt.natAbs ≤ 65535 := by rw [Packed.unsigned16 n small]; omega
  have val : u.get .X17 = .ofNat 64 n.toInt.natAbs := by
    rw [← BitVec.toNat_inj, value.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let b := ((u.put .X4 (u.get .X19)).put .X16 (u.get .X17)).put .X30 pc%L.listInteger_24
  have fb : Frame u b [.X4,.X16,.X30] := by unfold b; keep_registers
  obtain ⟨k, rfl⟩ := splitGas g 3
  obtain ⟨l, t, left, out, ft⟩ := Display.unsigned k (reserve+1) (by omega) le
    (s := b) (by simp [b, get_put, val])
  have ret : CPU.returnPC b .X30 = pc%L.listInteger_24 := by unfold b CPU.returnPC; rw [get_put, ite_eq_left rfl]; rfl
  obtain ⟨v, rfl⟩ := splitGas l 1
  rw [ret, internal (step%L.listInteger_24 _)] at out
  refine ⟨v, t, by omega, ?_, (Scratch.frame fa).trans ((Scratch.frame fr).trans
    ((Scratch.frame fb).trans (Scratch.frame ft))), ?_, Display.unsigned_printable _ le⟩
  · rw [pre]
    segment_pc L.listInteger_12 .. L.listInteger_20
    simp only [get_put, show XReg.X4 ≠ .X17 by decide, ite_false]
    exact out
  · rw [ft.reg _ (by decide)]
    simp [b, get_put, idx]

end Listing

end GWBasic.Proofs.Interactive.Entry.Flow
