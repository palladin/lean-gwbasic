import GWBasic.Proofs.Text.Listing.Tag
import GWBasic.Proofs.Text.ReadNumber

/-! Read the payload without letting its bytes become delimiters or
keyword tags. Small integers use the unsigned printer. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing

open Core AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword)
open Flow (packed size head address size_cons head_cons)
open Text.Control (Tokens)
open Text.Record (unpack unpackToken)
open Store.Extended (CodeOK tag printable_byte)

variable {m t : CPU.State} {stop gas reserve : Nat} {xs ys : Code} {x : Token}

open Display (Printable)

variable {v : Spec.Value}

def Written (m : CPU.State) (xs : Code) (stop reserve : Nat) (str : String) (run : Outcome) :=
  ∃ g t, reserve ≤ g ∧ run = output (encoded str) (segment g textpc%L.listBody t) ∧
    Saved m t ∧ t.get .X4 = .ofNat 64 (address stop xs) ∧ Printable (encoded str)

theorem Buffer.payload (h : Buffer stop (.numeric v :: xs) m) :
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

theorem Buffer.readCall (h : Buffer stop (.numeric v :: xs) m)
    (len : m.get .X15 = Packed.width v.kind)
    (pos : m.get .X19 = .ofNat 64 (address stop (.numeric v :: xs)+1))
    (pc : Int64) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+59) textpc%L.readPacked (m.put .X30 pc.toUInt64.toBitVec) = segment g pc t ∧
      Frame m t (.X30 :: Packed.loadRegs) ∧ t.get .X19 = .ofNat 64 (address stop xs) ∧
      Packed.Holds t v := by
  obtain ⟨step, fits, buf⟩ := h.payload
  obtain ⟨g, t, lo, run, fr, idx, val⟩ := Packed.readNumber gas pc fits len pos buf
  rw [step] at idx
  exact ⟨g, t, lo, run, fr, idx, val⟩

verify_text L.listInteger .. L.listInteger_24

theorem integer {n : Int16} (buf : Buffer stop (.numeric (.integer n) :: xs) m)
    (small : n.toUInt16.toNat < 32768)
    (pos : m.get .X4 = .ofNat 64 (address stop (.numeric (.integer n) :: xs)+1))
    (budget : reserve + 142 ≤ gas) :
    Written m xs stop reserve (toString n.toInt.natAbs) (segment gas textpc%L.listInteger m) := by
  obtain ⟨j, rfl⟩ : ∃ k, gas = k+59+3 := ⟨gas-62, by omega⟩
  let a := (m.put .X15 2).put .X19 (m.get .X4)
  have fa : Frame m a [.X15,.X19] := by unfold a; keep_registers
  obtain ⟨g, u, fuel, run, fr, idx, value⟩ := (buf.keep fa.mem).readCall
    (by simp [a, get_put]; rfl) (by simp [a, get_put, pos]) textpc%L.listInteger_12 j
  have pre : segment (j+59+3) textpc%L.listInteger m = segment g textpc%L.listInteger_12 u := by
    scan_segment L.listInteger .. L.listInteger_8
    simp only [get_put, show XReg.X15 ≠ .X4 by decide, ite_false]
    exact run
  have le : n.toInt.natAbs ≤ 65535 := by rw [Packed.unsigned16 n small]; omega
  have val : u.get .X17 = .ofNat 64 n.toInt.natAbs := by
    rw [← BitVec.toNat_inj, value.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let b := ((u.put .X4 (u.get .X19)).put .X16 (u.get .X17)).put .X30 textpc%L.listInteger_24
  have fb : Frame u b [.X4,.X16,.X30] := by unfold b; keep_registers
  obtain ⟨k, rfl⟩ := splitGas g 3
  obtain ⟨l, t, left, out, ft⟩ := Display.ForListing.unsigned k (reserve+1) (by omega) le
    (s := b) (by simp [b, get_put, val])
  have ret : CPU.returnPC b .X30 = textpc%L.listInteger_24 := by unfold b CPU.returnPC; rw [get_put, ite_eq_left rfl]; rfl
  obtain ⟨v, rfl⟩ := splitGas l 1
  rw [ret, Display.ForListing.internal (textstep%L.listInteger_24 _)] at out
  refine ⟨v, t, by omega, ?_, (Scratch.frame fa).trans ((Scratch.frame fr).trans
    ((Scratch.frame fb).trans (Scratch.frame ft))), ?_, Display.unsigned_printable _ le⟩
  · rw [pre]
    scan_segment L.listInteger_12 .. L.listInteger_20
    simp only [get_put, show XReg.X4 ≠ .X17 by decide, ite_false]
    exact out
  · rw [ft.reg _ (by decide)]
    simp [b, get_put, idx]


end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing
