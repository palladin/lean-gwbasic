import GWBasic.Proofs.Interactive.Listing.Load

/-! Detokenize packed numbers for LIST, EDIT and automatic correction.
The listing code saves X8 in X2 while the formatter uses X8. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)
open Spec (Keyword Token)
open Display (Printable)
open Store (tag CodeOK)

namespace Listing

open Spec.MBF (Precision unpack)
variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

variable {reserve : Nat}

verify_pc L.listSingle .. L.listFloating_32

private theorem restore {a b : CPU.State} (keep : Scratch 65408 a b Format.saved)
    (fr : Frame m a [.X4,.X2,.X7,.X30]) (reg : a.get .X2 = m.get .X8) :
    Saved m ((b.put .X8 (b.get .X2)).put .X30 pc%L.listFloating_32) := by
  refine ⟨fun h fits => (keep.low (h.same fr.mem) fits).same rfl, ?_⟩
  intro r hr
  have move : b.get .X2 = m.get .X8 := (keep.reg _ (by decide)).trans reg
  simp only [rowSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [get_put, move] <;> first
    | rfl
    | exact (keep.reg _ (by decide)).trans (fr.reg _ (by decide))

private theorem floating {prec : Precision} {bits : Nat}
    (regs : Packed.Number prec (unpack prec bits) m) (fit : bits < 2^(prec.width+8))
    (idx : m.get .X19 = .ofNat 64 (address stop xs))
    (budget : reserve + 2819 ≤ gas) :
    Written m xs stop reserve (Spec.MBF.render prec bits true) (segment gas pc%L.listFloating_8 m) := by
  let a := (((m.put .X4 (m.get .X19)).put .X2 (m.get .X8)).put .X7 1).put .X30 pc%L.listFloating_24
  have fa : Frame m a [.X4,.X2,.X7,.X30] := by unfold a; keep_registers
  obtain ⟨j, rfl⟩ : ∃ k, gas = k+2662+4 := ⟨gas-2666, by omega⟩
  obtain ⟨g, b, fuel, run, keep, out, _⟩ := Format.format (regs.frame fa) fit
    (listing := true) (by simp [a, get_put, Format.bit]) j
  have ret : CPU.returnPC a .X30 = pc%L.listFloating_24 := by unfold a CPU.returnPC; rw [get_put, ite_eq_left rfl]; rfl
  rw [ret] at run
  have pre : segment (j+2662+4) pc%L.listFloating_8 m = segment g pc%L.listFloating_24 b := by
    segment_pc L.listFloating_8 .. L.listFloating_20
    simp only [get_put, show XReg.X4 ≠ .X8 by decide, ite_false]
    exact run
  let c := (b.put .X8 (b.get .X2)).put .X30 pc%L.listFloating_32
  have fc : Frame b c [.X8,.X30] := by unfold c; keep_registers
  have saved : Saved m c := restore keep fa (by simp [a, get_put])
  obtain ⟨k, rfl⟩ : ∃ k, g = k+150+2 := ⟨g-152, by omega⟩
  have data := out.frame fc
  obtain ⟨l, t, left, put, ft⟩ := Format.putMagnitude data.endAt data.bytes data.nonempty data.bound k
  have endPC : CPU.returnPC c .X30 = pc%L.listFloating_32 := by unfold c CPU.returnPC; rw [get_put, ite_eq_left rfl]; rfl
  obtain ⟨u, rfl⟩ := splitGas l 1
  rw [endPC, internal (step%L.listFloating_32 _)] at put
  refine ⟨u, t, by omega, ?_, saved.trans (Scratch.frame ft), ?_, data.print⟩
  · rw [pre]
    segment_pc L.listFloating_24 .. L.listFloating_28
    exact put
  · rw [ft.reg _ (by decide), fc.reg _ (by decide), keep.reg _ (by decide)]
    simp [a, get_put, idx]

private theorem loadFloat {v : Spec.Value} (notInt : v.kind ≠ .integer)
    (buf : Buffer stop (.numeric v :: xs) m)
    (width : m.get .X15 = Packed.width v.kind)
    (pos : m.get .X4 = .ofNat 64 (address stop (.numeric v :: xs)+1))
    (budget : reserve + 2878 ≤ gas) :
    Written m xs stop reserve (v.magnitudeText true) (segment gas pc%L.listFloating m) := by
  obtain ⟨j, rfl⟩ : ∃ k, gas = k+57+2 := ⟨gas-59, by omega⟩
  let a := m.put .X19 (m.get .X4)
  have fa : Frame m a [.X19] := Frame.refl.put (by decide)
  obtain ⟨g, u, fuel, run, fr, idx, val⟩ := (buf.keep fa.mem).readCall
    ((fa.reg _ (by decide)).trans width) (by simp [a, get_put, pos]) pc%L.listFloating_8 j
  have pre : segment (j+57+2) pc%L.listFloating m = segment g pc%L.listFloating_8 u := by
    segment_pc L.listFloating .. L.listFloating_4
    exact run
  have out : Written u xs stop reserve (v.magnitudeText true) (segment g pc%L.listFloating_8 u) := by
    cases v with
    | integer => exact False.elim (notInt rfl)
    | single f => exact floating val.2 f.bits.toNat_lt idx (by omega)
    | double f => exact floating val.2 f.bits.toNat_lt idx (by omega)
  obtain ⟨l, t, left, put, keep, ptr, printable⟩ := out
  exact ⟨l, t, left, pre.trans put, (Scratch.frame fa).trans ((Scratch.frame fr).trans keep),
    ptr, printable⟩

theorem numbers : Numbers := by
  intro gas reserve stop xs m mode v buf ok pos budget
  cases v with
  | integer n =>
    simp [tokenWeight] at budget
    exact integer buf ok.2 pos (by omega)
  | single f =>
    simp [tokenWeight] at budget
    obtain ⟨g, rfl⟩ := splitGas gas 2
    have fr : Frame m (m.put .X15 4) [.X15] := Frame.refl.put (by decide)
    obtain ⟨l, t, left, put, keep, ptr, printable⟩ := loadFloat (by intro bad; cases bad) (buf.keep fr.mem)
      (by rw [get_put, ite_eq_left rfl]; rfl) ((fr.reg _ (by decide)).trans pos)
      (reserve := reserve) (gas := g) (by omega)
    exact ⟨l, t, left, (internal (step%L.listSingle _)).trans ((internal (step%L.listSingle_4 _)).trans put),
      (Scratch.frame fr).trans keep, ptr, printable⟩
  | double f =>
    simp [tokenWeight] at budget
    obtain ⟨g, rfl⟩ := splitGas gas 1
    have fr : Frame m (m.put .X15 8) [.X15] := Frame.refl.put (by decide)
    obtain ⟨l, t, left, put, keep, ptr, printable⟩ := loadFloat (by intro bad; cases bad) (buf.keep fr.mem)
      (by rw [get_put, ite_eq_left rfl]; rfl) ((fr.reg _ (by decide)).trans pos)
      (reserve := reserve) (gas := g) (by omega)
    exact ⟨l, t, left, (internal (step%L.listDouble _)).trans put, (Scratch.frame fr).trans keep,
      ptr, printable⟩

theorem renderLine : Render := Listing.render numbers

end Listing

end GWBasic.Proofs.Interactive.Entry.Flow
