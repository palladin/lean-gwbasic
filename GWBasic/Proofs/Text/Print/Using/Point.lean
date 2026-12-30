import GWBasic.Proofs.Text.Print.Using.Put

/-! Insert a decimal point when X3 reaches the requested precision. The zero-fraction case bypasses this store. -/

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


theorem putPoint (h : At n textpc%L.fieldPut_28 s m) (state : State s cs neg places i)
    (value : Carry s z) (room : cs.length < 128) (gas : Nat) :
    ∃ t u, Safe s t ∧ At n textpc%L.fixedFieldDigit t u ∧
      State t ('.'::cs) neg places i ∧ Carry t z ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let r := s.put .X0 46
  let b := r.put .X19 (r.get .X19-1)
  have f : Frame s b [.X0,.X19] := (Frame.refl.put (by decide)).put (by decide)
  have ptr : b.get .X19 = .ofNat 64 (offset ('.'::cs)) := by
    simp [b,r,get_put,state.ptr]
    exact dec room
  have val : CPU.byte (b.get .X0) = '.'.toNat.toUInt8 := by
    rw [show b.get .X0 = 46 by simp [b,r,get_put]];rfl
  obtain ⟨c,hc,kc,ec⟩ := h.step (textstep%L.fieldPut_28 _) (gas+3)
  obtain ⟨d,hd,kd,ed⟩ := hc.step (textstep%L.fieldPut_32 r) (gas+2)
  obtain ⟨t,e,ft,eq,buf,he,ke,ee⟩ := stored hd (state.toSuffix.same f.mem) room ptr (by decide) val (gas+1)
  obtain ⟨u,last,ku,eu⟩ := he.step (textstep%L.fieldPut_40 _) gas
  refine ⟨t,u,(Scratch.frame f).trans ft,last,⟨buf,?_,?_,?_,?_,?_,?_⟩,value.keep ?_,
    kc.trans (kd.trans (ke.trans ku)),by rw [ec,ed,ee,eu]⟩
  · rw [eq];exact ptr
  · rw [eq,f.reg _ (by decide),state.base]
  · rw [eq,f.reg _ (by decide),state.sign]
  · rw [eq,f.reg _ (by decide),state.decimal]
  · rw [eq,f.reg _ (by decide),state.ten]
  · rw [eq,f.reg _ (by decide),state.count]
  · intro reg mem
    simp at mem
    rcases mem with rfl|rfl <;> rw [eq,f.reg _ (by decide)]

def nextPC (z i places : Nat) : Int64 :=
  if i ≤ places ∨ z ≠ 0 then textpc%L.fixedFieldDigit else textpc%L.fieldMore_8

theorem decideDigit (state : State s cs neg places i) (value : Carry s z)
    (count : i ≤ 128) (short : places ≤ 24) :
    ∃ t, Frame s t [] ∧ Path 5 textpc%L.fieldPut_16 s
      (if i = places then textpc%L.fieldPut_28 else nextPC z i places) t := by
  let a := compared s .X3 (s.get .X7)
  have fr : Frame s a [] := Frame.refl.cmp
  have eq : a.equal = true ↔ i = places := by
    rw [compared_eq,state.count,state.decimal,beq_iff_eq];exact Entry.Store.ofNat_eq (by omega) (by omega)
  have lt : (!a.ge) = true ↔ i < places := by
    rw [compared_ge,state.count,state.decimal,Bool.not_eq_true',decide_eq_false_iff_not,
      Entry.Store.ofNat_ge (by omega) (by omega)];omega
  have path := steps% L.fieldPut_16 .. L.fieldPut_20 from s
  rw [BitVec.shiftLeft_zero] at path
  refine ⟨a,fr,?_⟩
  by_cases less : i < places
  · rw [ite_eq_left (lt.mpr less)] at path
    rw [ite_eq_right (by omega),nextPC,ite_eq_left (.inl (by omega))]
    exact path.extend (by decide)
  rw [ite_eq_right (mt lt.mp less)] at path
  have q := path.add (Path.step (textstep%L.fieldPut_24 a))
  have ne : (!a.equal) = true ↔ i ≠ places := by simp [←eq]
  by_cases same : i = places
  · rw [ite_eq_right (mt ne.mp (fun h => h same))] at q
    rw [ite_eq_left same];exact q.extend (by decide)
  rw [ite_eq_left (ne.mpr same)] at q
  rw [ite_eq_right same,nextPC]
  have r := q.add (Path.step (textstep%L.fieldMore a))
  by_cases zero : z = 0
  · subst z
    rw [fr.reg _ (by decide),value.zero.mpr rfl,ite_eq_right (by decide)] at r
    rw [ite_eq_right (by omega)]
    have end' := r.add (Path.step (textstep%L.fieldMore_4 a))
    rw [fr.reg _ (by decide),value.stop,ite_eq_right (by decide)] at end'
    exact end'
  rw [fr.reg _ (by decide),ite_eq_left (bne_iff_ne.mpr (mt value.zero.mp zero))] at r
  rw [ite_eq_left (.inr zero)]
  exact r.extend (by decide)

end GWBasic.Proofs.Text.Print.Using
