import GWBasic.Proofs.Interactive.Format.Render

/-! Device calls for the formatted magnitude. In EDIT the capture
buffer observes exactly the same bytes, up to its remaining space. -/

namespace GWBasic.Proofs.Interactive.Entry.Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open Packed (Number Normal Storable)

variable {p : Precision} {x : Magnitude} {s t : CPU.State} {gas reserve : Nat}

open Display (Printable digit)
variable {n k i : Nat} {cs : List Char}

variable {a : Nat} {b : UInt8} {bs : List UInt8} {rs : List XReg}

variable {power : Int} {listing whole : Bool}

verify_pc 9488 .. 9520

abbrev putRegs : List XReg := [.X0,.X20,.X27,.X30]

private theorem putOne (pos : s.get .X20 = .ofNat 64 i) (fit : i < 65536)
    (byte : s.read (.ofNat 64 i) = b) (gas : Nat) :
    ∃ t, segment (gas+5) 9496 s = Trace.put b (segment gas 9512 t) ∧
      Frame s t putRegs ∧ t.get .X20 = .ofNat 64 (i+1) := by
  segment_pc 9496 .. 9504
  rw [segment_put]
  simp [get_put, read_put, CPU.returnPC, pos, small_mask fit, byte, byte_widen]
  rw [show ({toUInt64 := 9508} : Int64) = 9508 from rfl, internal (at9508 _)]
  refine ⟨_, rfl, ?_, ?_⟩
  · keep_registers
  · simp [get_put, pos, BitVec.ofNat_add]

private theorem putLoop (pos : s.get .X20 = .ofNat 64 i)
    (stop : s.get .X19 = .ofNat 64 (i+bs.length))
    (fit : i+bs.length ≤ 65536) (buf : bytesAt s i bs) (ne : bs ≠ []) (gas : Nat) :
    ∃ t, segment (gas+1+7*bs.length) 9496 s =
      Trace.emit bs (segment gas (CPU.returnPC s .X28) t) ∧ Frame s t putRegs := by
  induction bs generalizing i s with
  | nil => contradiction
  | cons b bs ih =>
    rw [List.length_cons, show i+(bs.length+1) = i+1+bs.length by omega] at stop fit
    obtain ⟨first, rest⟩ := bytesAt.cons.mp buf
    obtain ⟨u, put, fr, next⟩ := putOne pos (by omega) first (gas+1+7*bs.length+2)
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, put]
    segment_pc 9512 .. 9516
    rw [BitVec.shiftLeft_zero]
    have cmp : Frame u (compared u .X20 (u.get .X19)) [] := Frame.refl.cmp
    have saved := fr.trans (cmp.weaken (by decide))
    have eq : u.get .X20 = u.get .X19 ↔ bs = [] := by
      rw [next, fr.reg _ (by decide), stop, Store.ofNat_eq (by omega) (by omega), ← List.length_eq_zero_iff]
      omega
    by_cases empty : bs = []
    · subst bs
      rw [ite_eq_right (by simp [compared_eq, eq]), List.length_nil, Nat.mul_zero, Nat.add_zero,
        internal (at9520 _)]
      refine ⟨_, ?_, saved⟩
      rw [CPU.returnPC, saved.reg _ (by decide)]; rfl
    · rw [ite_eq_left (by simp [compared_eq, eq, empty])]
      obtain ⟨t, run, ft⟩ := ih ((cmp.reg _ (by decide)).trans next)
        ((saved.reg _ (by decide)).trans stop) fit (rest.same saved.mem) empty
      rw [CPU.returnPC, saved.reg _ (by decide)] at run
      exact ⟨_, by rw [run, Trace.cons]; rfl, saved.trans ft⟩

abbrev emitRegs : List XReg := .X28 :: putRegs

theorem putMagnitude (pos : s.get .X19 = .ofNat 64 (64512+bs.length))
    (buf : bytesAt s 64512 bs) (lo : 0 < bs.length) (hi : bs.length ≤ 21) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+150) 9488 s =
      Trace.emit bs (segment g (CPU.returnPC s .X30) t) ∧ Frame s t emitRegs := by
  let a := (s.put .X28 (s.get .X30)).put .X20 64512
  have fr : Frame s a [.X28,.X20] := by unfold a; keep_registers
  obtain ⟨g, fuel⟩ : ∃ g, gas+148 = g+1+7*bs.length := ⟨gas+147-7*bs.length, by omega⟩
  obtain ⟨t, run, ft⟩ := putLoop (s := a) (by simp [a, get_put]) ((fr.reg _ (by decide)).trans pos)
    (by omega) (buf.same fr.mem) (List.length_pos_iff.mp lo) g
  have ret : CPU.returnPC a .X28 = CPU.returnPC s .X30 := by simp [a, CPU.returnPC, get_put]
  rw [ret, ← fuel] at run
  exact ⟨g, t, by omega, (internal (at9488 _)).trans ((internal (at9492 _)).trans run),
    (fr.weaken (by decide)).trans (ft.weaken (by decide))⟩

end GWBasic.Proofs.Interactive.Entry.Format
