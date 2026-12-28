import GWBasic.Proofs.Interactive.Print.Magnitude
import GWBasic.Proofs.Interactive.Print.Place

namespace GWBasic.Proofs.Interactive.Entry.Flow.Printing

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {stop : Nat} {xs : Code} {v : Value}

private theorem cells (v : Value) : v.text.length = v.magnitudeText.length + 2 := by
  rw [Value.text, String.length_append, String.length_append]
  have one : (if v.negative then "-" else " ").length = 1 := by split <;> rfl
  rw [one, show " ".length = 1 by rfl]
  omega

theorem number (h : Status s p stop m) (cur : Cursor stop xs m)
    (val : Packed.Holds m v) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+2883) pc%L.item_28 m =
      output (encoded (Spec.place s.column v.text).1) (exec g pc%L.printFirst t) ∧
      Status {s with column := (Spec.place s.column v.text).2} p stop t ∧ Cursor stop xs t := by
  obtain ⟨g, a, lo, first, scratch, ready, len⟩ := measure val (gas+216)
  obtain ⟨ctx, next⟩ := preserve h cur scratch
  obtain ⟨j, rfl⟩ := splitGas g 12
  obtain ⟨u, b, low, second, fb⟩ := row a j
  obtain ⟨i, rfl⟩ : ∃ i, u = i+38+2 := ⟨u-40, by omega⟩
  let c := b.put .X6 (b.get .X6 + 2)
  have fc : Frame a c [.X30,.X6] := (fb.weaken (by decide)).put (by decide)
  have width : c.get .X6 = .ofNat 64 v.text.length := by
    simp [c, get_put, fb.reg .X6 (by decide), len, cells, BitVec.ofNat_add]
  have small : v.text.length ≤ 255 := by rw [cells]; have := ready.length; omega
  obtain ⟨k, d, spare, begin, fd, col⟩ := beginItem ctx.active.width small
    ((fc.reg _ (by decide)).trans ctx.active.column) width pc%L.padding_8 i
  obtain ⟨q, rfl⟩ := splitGas k 164
  have sg := (fd.reg .X23 (by decide)).trans ((fc.reg _ (by decide)).trans
    ((scratch.reg _ (by decide)).trans val.1))
  obtain ⟨l, t, enough, last, ft⟩ := writeNumber (v := v) sg ((ready.keep fc).keep fd) q
  rw [first, second]
  execute_pc L.padding .. L.padding_4
  change exec (i+38) pc%L.beginItem (c.put .X30 pc%L.padding_8) = _ at begin
  rw [begin, last, (place _ _).1, (place _ _).2]
  exact ⟨l,t,by omega, (output_append _ _ _).symm,
    ((ctx.keep fc).col fd (after_bound ctx.active.width _) col).keep ft,
    ((next.keep fc).keep fd).keep ft⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Printing
