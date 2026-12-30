import GWBasic.Proofs.Text.Print.Using.Prefix

/-! Pad to the left when the number fits. A field that is too narrow receives a single percent sign in place of padding. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}


structure Sized (s : CPU.State) (cs : List Char) : Prop extends TextAt s cs where
  len : s.get .X6 = .ofNat 64 cs.length

theorem Sized.keep (h : Sized s cs) (fr : Frame s t rs)
    (keep : ∀ r ∈ [XReg.X19,.X6], r ∉ rs := by decide) : Sized t cs :=
  ⟨⟨h.toSuffix.same fr.mem,(fr.reg _ (keep _ (by decide))).trans h.ptr⟩,
    (fr.reg _ (keep _ (by decide))).trans h.len⟩

private theorem lengthAdd (h : TextAt s (c::cs)) (len : s.get .X6 = .ofNat 64 cs.length) :
    Sized (s.put .X6 (s.get .X6+1)) (c::cs) := by
  refine ⟨⟨h.toSuffix.same rfl,by simp [get_put,h.ptr]⟩,?_⟩
  simp [get_put,len,BitVec.ofNat_add]

theorem over (h : At n textpc%L.fieldLength_20 s m) (buf : Sized s cs)
    (room : cs.length < 128) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ Sized t ('%'::cs) ∧ At n textpc%L.fieldOutput t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have path : Path 2 textpc%L.fieldLength_20 s textpc%L.fieldLength_28 (prior s '%') := by
    have p := steps% L.fieldLength_20 .. L.fieldLength_24 from s
    simp only [get_put,reduceCtorEq,ite_false] at p
    exact p
  obtain ⟨j,a,b,lo,fa,eq,last,hb,kb,eb⟩ := prepend h buf.toTextAt room (by decide) path (gas+2)
  obtain ⟨g,rfl⟩ := splitGas j 2
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.fieldLength_32 a) (g+1)
  obtain ⟨u,hu,ku,eu⟩ := hd.step (textstep%L.fieldLength_36 _) g
  have ft : Frame a (a.put .X6 (a.get .X6+1)) [.X6] := Frame.refl.put (by decide)
  exact ⟨g,_,u,by omega,fa.trans (Scratch.frame ft),lengthAdd last ((eq _ (by decide)).trans buf.len),
    hu,kb.trans (kd.trans ku),by rw [eb,ed,eu]⟩

theorem blank (h : At n textpc%L.fieldPad s m) (buf : Sized s cs)
    (target : s.get .X5 = .ofNat 64 width) (small : cs.length < width) (short : width ≤ 24) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ Sized t (' '::cs) ∧ t.get .X5 = .ofNat 64 width ∧
      At n (if cs.length+1 < width then textpc%L.fieldPad else textpc%L.fieldOutput) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have path : Path 2 textpc%L.fieldPad s textpc%L.fieldPad_8 (prior s ' ') := by
    have p := steps% L.fieldPad .. L.fieldPad_4 from s
    simp only [get_put,reduceCtorEq,ite_false] at p
    exact p
  obtain ⟨j,a,b,lo,fa,eq,last,hb,kb,eb⟩ := prepend h buf.toTextAt (by omega) (by decide) path (gas+3)
  obtain ⟨g,rfl⟩ := splitGas j 3
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.fieldPad_12 a) (g+2)
  let r := a.put .X6 (a.get .X6+1)
  have size := lengthAdd last ((eq _ (by decide)).trans buf.len)
  have f : Frame a r [.X6] := Frame.refl.put (by decide)
  have pos := (f.reg .X5 (by decide)).trans ((eq _ (by decide)).trans target)
  obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.fieldPad_16 r) (g+1)
  rw [BitVec.shiftLeft_zero] at he
  let t := compared r .X6 (r.get .X5)
  have test : (!t.ge) = true ↔ cs.length+1 < width := by
    rw [compared_ge,show r.get .X6 = .ofNat 64 (cs.length+1) from size.len,pos,
      Bool.not_eq_true',decide_eq_false_iff_not,Entry.Store.ofNat_ge (by omega) (by omega)];omega
  obtain ⟨u,hu,ku,eu⟩ := he.step (textstep%L.fieldPad_20 t) g
  simp only [test] at hu
  have fc : Frame r t [] := Frame.refl.cmp
  exact ⟨g,t,u,by omega,fa.trans (Scratch.frame f.cmp),size.keep fc,(fc.reg _ (by decide)).trans pos,
    hu,kb.trans (kd.trans (ke.trans ku)),by rw [eb,ed,ee,eu]⟩

end GWBasic.Proofs.Text.Print.Using
