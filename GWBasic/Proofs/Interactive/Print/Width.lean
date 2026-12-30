import GWBasic.Proofs.Interactive.Expression.Context

/-! All strings emitted by PRINT consist of printable ASCII. In this
range the byte count used by the assembly is also the column count. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Printing

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Value)

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {stop : Nat}
  {xs : Code} {v : Value} {rs : List XReg} {str : String}

open Display (Printable Width)
open Packed (Holds)
open Spec.MBF (Precision unpack render)

theorem asciiString {bs : List UInt8} (pr : Printable bs) :
    encoded (String.ofList (Reader.chars bs)) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [show Reader.chars (b :: bs) = [Char.ofNat b.toNat] ++ Reader.chars bs from rfl,
      String.ofList_append, encoded_append, ← String.singleton_eq_ofList, Display.asciiByte b (pr b (by simp)).2,
      ih (fun c h => pr c (by simp [h]))]
    rfl

theorem count (pr : Printable (encoded str)) : (encoded str).length = str.length := by
  have eq : String.ofList (Reader.chars (encoded str)) = str := by
    apply String.toByteArray_inj.mp
    have same := asciiString pr
    exact ByteArray.ext (Array.toList_inj.mp same)
  exact (by simp [Reader.chars] : (encoded str).length =
    (String.ofList (Reader.chars (encoded str))).length).trans (congrArg String.length eq)

/-- Integer digits are produced in registers, decimal floating digits
are already formatted into the display buffer. -/
inductive Ready (m : CPU.State) : String → Prop where
  | integer {n k : Nat} (kind : m.get .X15 = 2) (small : n ≤ 65535)
      (w : Width n k) (bound : k ≤ 4) (val : m.get .X16 = .ofNat 64 n)
      (power : m.get .X21 = .ofNat 64 (10^k)) : Ready m (toString n)
  | float {str : String} (kind : m.get .X15 ≠ 2) (out : Format.Output false str m) : Ready m str

theorem Ready.length (h : Ready m str) : str.length ≤ 21 := by
  cases h with
  | integer _ _ w bound => rw [w.count]; omega
  | float _ out => rw [← count out.print]; exact out.bound

abbrev needed : List XReg := [.X15,.X16,.X21,.X19,.X3]

theorem Ready.keep (h : Ready m str) (fr : Frame m t rs)
    (keep : ∀ r ∈ needed, r ∉ rs := by decide) : Ready t str := by
  cases h with
  | integer code small w bound val power =>
    exact .integer ((fr.reg _ (keep _ (by decide))).trans code) small w bound
      ((fr.reg _ (keep _ (by decide))).trans val) ((fr.reg _ (keep _ (by decide))).trans power)
  | float code out =>
    exact .float (by rw [fr.reg _ (keep _ (by decide))]; exact code)
      (out.frame fr (fun r hr => keep r (by simp [needed] at hr ⊢; grind)))

verify_pc L.item_28 .. L.measureInteger_8

private theorem integer {z : Int16} (val : Holds m (.integer z)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+30) pc%L.measureInteger m = exec g pc%L.checkIntegerRow t ∧
      Scratch 65408 m t Format.saved ∧ Ready t (toString z.toInt.natAbs) ∧
      t.get .X6 = .ofNat 64 (toString z.toInt.natAbs).length := by
  let n := z.toInt.natAbs
  have small : n ≤ 65535 := Nat.le_trans (Conversion.intBound z) (by decide)
  obtain ⟨k, bound, w⟩ := Display.digits16 small
  obtain ⟨j, fuel⟩ : ∃ j, gas ≤ j ∧ gas+30 = j+1+7+5*k+2 := ⟨gas+20-5*k, by omega⟩
  let a := (m.put .X16 (m.get .X17)).put .X30 pc%L.measureInteger_8
  have fr : Frame m a [.X16,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have num : a.get .X16 = .ofNat 64 n := by
    unfold n
    rw [show a.get .X16 = m.get .X17 by simp [a, get_put], ← val.2.2]; simp
  obtain ⟨b, step, fb, len, power⟩ := Display.measure small w bound num (j+1)
  have run := segment_exec step
  rw [show CPU.returnPC a .X30 = pc%L.measureInteger_8 by simp [CPU.returnPC, a, get_put]; rfl] at run
  let t := b.put .X3 1
  have ft : Frame b t [.X3] := Frame.refl.put (by decide)
  rw [fuel.2, more (step%L.measureInteger _), more (step%L.measureInteger_4 _), run, more (step%L.measureInteger_8 _)]
  refine ⟨j, t, fuel.1, rfl, ((Scratch.frame fr).trans (Scratch.frame fb)).trans (Scratch.frame ft),
    .integer ?_ small w bound ?_ ((ft.reg _ (by decide)).trans power), ?_⟩
  · rw [ft.reg _ (by decide), fb.reg _ (by decide), fr.reg _ (by decide)]; exact val.2.1
  · rw [ft.reg _ (by decide), fb.reg _ (by decide), num]
  · change t.get .X6 = .ofNat 64 (toString n).length
    rw [w.count, ft.reg _ (by decide), len]

private theorem float {prec : Precision} {bits : Nat}
    (val : Packed.Number prec (unpack prec bits) m) (fit : bits < 2^(prec.width+8)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+2665) pc%L.item_36 m = exec g pc%L.checkIntegerRow t ∧
      Scratch 65408 m t Format.saved ∧ Ready t (render prec bits false) ∧
      t.get .X6 = .ofNat 64 (render prec bits false).length := by
  let a := (m.put .X7 0).put .X30 pc%L.item_44
  have fr : Frame m a [.X7,.X30] := (Frame.refl.put (by decide)).put (by decide)
  obtain ⟨g, t, lo, step, ft, out, len⟩ := Format.format (listing := false) (val.frame fr) fit
    (by simp [a, get_put]; rfl) (gas+1)
  have run := segment_exec step
  rw [show gas+1+Format.extra+2662 = gas+2663 by rfl,
    show CPU.returnPC a .X30 = pc%L.item_44 by simp [CPU.returnPC, a, get_put]; rfl] at run
  obtain ⟨j, rfl⟩ := splitGas g 1
  rw [more (step%L.item_36 _), more (step%L.item_40 _), run, more (step%L.item_44 _)]
  have keep := (Scratch.frame fr).trans ft
  have ne : t.get .X15 ≠ 2 := by rw [keep.reg _ (by decide), val.code]; cases prec <;> decide
  rw [count out.print] at len
  exact ⟨j, t, by omega, rfl, keep, .float ne out, len⟩

theorem measure (val : Holds m v) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+2667) pc%L.item_28 m = exec g pc%L.checkIntegerRow t ∧
      Scratch 65408 m t Format.saved ∧ Ready t v.magnitudeText ∧
      t.get .X6 = .ofNat 64 v.magnitudeText.length := by
  have fr : Frame m (compared m .X15 2) [] := Frame.refl.cmp
  execute_pc L.item_28 .. L.item_32
  cases v with
  | integer z =>
    rw [ite_eq_left (by rw [compared_eq, val.2.1]; rfl)]
    obtain ⟨g, t, lo, run, ft, out, len⟩ := integer (val.frame fr) (gas+2635)
    exact ⟨g, t, by omega, run, (Scratch.frame fr).trans ft, out, len⟩
  | single f | double f =>
    rw [ite_eq_right (by rw [compared_eq, val.width_eq, Value.kind]; decide)]
    obtain ⟨g, t, lo, run, ft, out, len⟩ := float (val.frame fr).2 f.bits.toNat_lt gas
    exact ⟨g, t, lo, run, (Scratch.frame fr).trans ft, out, len⟩

theorem preserve (h : Status s p stop m) (cur : Cursor stop xs m)
    (fr : Scratch 65408 m t Format.saved) : Status s p stop t ∧ Cursor stop xs t := by
  have a := h.active
  refine ⟨⟨⟨a.valid, fr.stored (by decide) a.stored, (fr.reg _ (by decide)).trans a.limit, a.width,
    (fr.reg _ (by decide)).trans a.column, (fr.reg _ (by decide)).trans a.direct,
    a.frames.preserve (fun buf window => fr.low buf (by omega)), ?_⟩,
    h.place.keep (fr.reg _ (by decide)) rfl, h.source⟩, fr.buffer (by decide) cur.toBuffer,
    (fr.reg _ (by decide)).trans cur.ptr, (fr.reg _ (by decide)).trans cur.val⟩
  exact fun n eq => ⟨(a.location n eq).1, (fr.reg _ (by decide)).trans (a.location n eq).2⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Printing
