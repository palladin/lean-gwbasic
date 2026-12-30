import GWBasic.Proofs.Text.Print.Using.Align

/-! Prove the padding loop by the number of cells remaining. It stops exactly at the field width. -/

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


theorem spaces (h : At n (if cs.length < width then textpc%L.fieldPad else textpc%L.fieldOutput) s m)
    (buf : Sized s cs) (target : s.get .X5 = .ofNat 64 width) (small : cs.length ≤ width)
    (short : width ≤ 24) (k : Nat) (count : width = cs.length+k) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ Sized t (List.replicate k ' ' ++ cs) ∧ At n textpc%L.fieldOutput t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+6*k) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction k generalizing s m cs gas with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    exact ⟨gas,s,m,Nat.le_refl _,Scratch.refl,buf,h,.refl _,rfl⟩
  | succ k ih =>
    rw [ite_eq_left (by omega)] at h
    obtain ⟨j,a,b,le,fa,buf',pos,hb,kb,eb⟩ := blank h buf target (by omega) short (gas+6*k)
    obtain ⟨l,rfl⟩ := splitGas j (6*k)
    obtain ⟨g,t,u,low,ft,result,last,ku,eu⟩ := ih (cs:=' '::cs) hb buf' pos
      (by rw [List.length_cons];omega) (by rw [List.length_cons];omega) l
    rw [List.replicate_succ',List.append_assoc]
    exact ⟨g,t,u,by omega,fa.trans ft,result,last,kb.trans ku,by rw [Nat.mul_succ,←Nat.add_assoc,eb,eu]⟩

def aligned (cs : List Char) (width : Nat) :=
  if cs.length > width then '%'::cs else List.replicate (width-cs.length) ' ' ++ cs

theorem align (h : At n textpc%L.fieldLength_8 s m) (buf : Sized s cs)
    (target : s.get .X5 = .ofNat 64 width) (room : cs.length < 128) (short : width ≤ 24) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ Sized t (aligned cs width) ∧ At n textpc%L.fieldOutput t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+147) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let a := compared s .X6 (s.get .X5)
  have f : Frame s a [] := Frame.refl.cmp
  have eq : a.equal = true ↔ cs.length = width := by
    rw [compared_eq,buf.len,target,beq_iff_eq];exact Entry.Store.ofNat_eq (by omega) (by omega)
  have test : (!a.ge) = true ↔ cs.length < width := by
    rw [compared_ge,buf.len,target,Bool.not_eq_true',decide_eq_false_iff_not,
      Entry.Store.ofNat_ge (by omega) (by omega)];omega
  obtain ⟨b,hb,kb,eb⟩ := h.step (textstep%L.fieldLength_8 s) (gas+146)
  rw [BitVec.shiftLeft_zero] at hb
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.fieldLength_12 a) (gas+145)
  by_cases same : cs.length = width
  · rw [ite_eq_left (eq.mpr same)] at hd
    rw [aligned,ite_eq_right (by omega),show width-cs.length = 0 by omega]
    exact ⟨_,a,d,by omega,Scratch.frame f,buf.keep f,hd,kb.trans kd,eb.trans ed⟩
  rw [ite_eq_right (mt eq.mp same)] at hd
  obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.fieldLength_16 a) (gas+144)
  by_cases long : cs.length > width
  · rw [ite_eq_right (mt test.mp (by omega))] at he
    rw [aligned,ite_eq_left long]
    obtain ⟨g,t,u,le,fr,last,hu,ku,eu⟩ := over he (buf.keep f) room (gas+139)
    exact ⟨g,t,u,by omega,(Scratch.frame f).trans fr,last,hu,kb.trans (kd.trans (ke.trans ku)),
      by rw [eb,ed,ee,eu]⟩
  have lt : cs.length < width := by omega
  rw [ite_eq_left (test.mpr lt)] at he
  rw [aligned,ite_eq_right long]
  obtain ⟨j,cost⟩ := splitGas (gas+144) (6*(width-cs.length))
  obtain ⟨g,t,u,le,fr,last,hu,ku,eu⟩ := spaces (by rw [ite_eq_left lt];exact he) (buf.keep f)
    ((f.reg _ (by decide)).trans target) (by omega) short (width-cs.length) (by omega) j
  exact ⟨g,t,u,by omega,(Scratch.frame f).trans fr,last,hu,kb.trans (kd.trans (ke.trans ku)),
    by rw [eb,ed,ee,cost,eu]⟩

end GWBasic.Proofs.Text.Print.Using
