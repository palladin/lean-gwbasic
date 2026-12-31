import GWBasic.Proofs.Text.Print.Using.Buffer

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge splitGas Scratch)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places : Nat} {b : UInt8}
  {rs : List XReg} {cs : List Char} {c : Char} {neg : Bool} {d e : MachineData} {p q : Word}
  {z : Nat} {a : CPU.State}

/-! The value about to be written is X17 times a power of ten. An outstanding power supplies a zero without forming the product in a register. -/

structure Carry (s : CPU.State) (z : Nat) : Prop where
  repr : ∃ a k : Nat, a < 2^64 ∧ k < 2^64 ∧ (a = 0 → k = 0) ∧
    s.get .X17 = .ofNat 64 a ∧ s.get .X16 = .ofNat 64 k ∧ z = a * 10^k

theorem Carry.zero (h : Carry s z) : s.get .X17 = 0 ↔ z = 0 := by
  obtain ⟨a,k,lo,_,_,val,_,eq⟩ := h.repr
  rw [val,eq,Nat.mul_eq_zero]
  exact (Entry.Store.ofNat_eq (y:=0) lo (by decide)).trans (or_iff_left (Nat.ne_of_gt (Nat.pow_pos (by decide)))).symm

theorem Carry.stop (h : Carry s 0) : s.get .X16 = 0 := by
  obtain ⟨a,k,_,_,cond,_,ex,eq⟩ := h.repr
  have off := (Nat.mul_eq_zero.mp eq.symm).resolve_right (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  rw [ex,cond off];rfl

theorem Carry.keep (h : Carry s z) (same : ∀ r ∈ [XReg.X16,.X17], t.get r = s.get r) :
    Carry t z := by
  obtain ⟨a,k,lo,hi,cond,val,ex,eq⟩ := h.repr
  exact ⟨a,k,lo,hi,cond,(same _ (by decide)).trans val,(same _ (by decide)).trans ex,eq⟩

abbrev extractRegs : List XReg := [.X0,.X16,.X17,.X20]

theorem extract (h : Carry s z) (ten : s.get .X5 = 10) :
    ∃ t, Frame s t extractRegs ∧ Path 4 textpc%L.fixedFieldDigit s textpc%L.fieldPut t ∧
      t.get .X0 = .ofNat 64 (z % 10) ∧ Carry t (z/10) := by
  obtain ⟨a,k,lo,hi,cond,val,ex,rfl⟩ := h.repr
  have p := Path.step (textstep%L.fixedFieldDigit s)
  cases k with
  | zero =>
    rw [ite_eq_left (by rw [ex];rfl)] at p
    have q := steps% L.fieldDivide .. L.fieldDivide_8 from s
    let r := s.put .X20 (s.get .X17 / s.get .X5)
    let y := r.put .X0 (r.get .X17 - r.get .X20 * r.get .X5)
    let t := y.put .X17 (y.get .X20)
    have fr : Frame s t extractRegs := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
    have div : r.get .X20 = .ofNat 64 (a/10) := by
      rw [show r.get .X20 = s.get .X17 / s.get .X5 by simp [r,get_put],val,ten]
      exact Entry.Display.divNat lo (by decide : 10 < 2^64)
    rw [Nat.pow_zero,Nat.mul_one]
    refine ⟨t,fr,p.add q,?_,⟨a/10,0,by omega,by decide,fun _ => rfl,?_,?_,by simp⟩⟩
    · have f : Frame s r [.X20] := Frame.refl.put (by decide)
      rw [show t.get .X0 = r.get .X17 - r.get .X20 * r.get .X5 by simp [t,y,get_put],
        f.reg .X17 (by decide),val,div,f.reg .X5 (by decide),ten]
      exact Entry.Display.modNat lo (by decide : 10 < 2^64)
    · simp [t,y,get_put,div]
    · simp [t,y,r,get_put,ex]
  | succ k =>
    rw [ite_eq_right (by rw [ex,beq_iff_eq];exact mt (Entry.Store.ofNat_eq (y:=0) hi (by decide)).mp (by omega))] at p
    have q := steps% L.fixedFieldDigit_4 .. L.fixedFieldDigit_12 from s
    simp only [get_put,reduceCtorEq,ite_false] at q
    let t := (s.put .X0 0).put .X16 (s.get .X16-1)
    have fr : Frame s t extractRegs := (Frame.refl.put (by decide)).put (by decide)
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_mod_left,Nat.mul_div_cancel _ (by decide)]
    refine ⟨t,fr,p.add q,by simp [t,get_put],⟨a,k,lo,by omega,by intro e;have := cond e;omega,?_,?_,rfl⟩⟩
    · simp [t,get_put,val]
    rw [show t.get .X16 = s.get .X16 - 1 by simp [t,get_put],ex,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

/-! Write one decimal digit directly into the scratch area and advance the digit count. The byte cursor also moves for a decimal point. -/

structure State (s : CPU.State) (cs : List Char) (neg : Bool) (places i : Nat) : Prop extends Suffix s cs where
  ptr : s.get .X19 = .ofNat 64 (offset cs)
  base : s.get .X8 = 64640
  sign : s.get .X23 = Entry.Packed.signWord neg
  decimal : s.get .X7 = .ofNat 64 places
  ten : s.get .X5 = 10
  count : s.get .X3 = .ofNat 64 i

theorem State.keep (h : State s cs neg places i) (fr : Frame s t rs)
    (keep : ∀ r ∈ [XReg.X19,.X8,.X23,.X7,.X5,.X3], r ∉ rs := by decide) :
    State t cs neg places i :=
  ⟨h.toSuffix.same fr.mem,(fr.reg _ (keep _ (by decide))).trans h.ptr,
    (fr.reg _ (keep _ (by decide))).trans h.base,(fr.reg _ (keep _ (by decide))).trans h.sign,
    (fr.reg _ (keep _ (by decide))).trans h.decimal,(fr.reg _ (keep _ (by decide))).trans h.ten,
    (fr.reg _ (keep _ (by decide))).trans h.count⟩

private theorem ascii (h : i < 10) :
    CPU.byte (BitVec.ofNat 64 i + 48) = i.digitChar.toNat.toUInt8 ∧ i.digitChar.toNat ≤ 255 := by
  have all : ∀ k : Fin 10, CPU.byte (BitVec.ofNat 64 k.val + 48) = k.val.digitChar.toNat.toUInt8 ∧
      k.val.digitChar.toNat ≤ 255 := by decide +kernel
  exact all ⟨_,h⟩

theorem putDigit (h : At n textpc%L.fixedFieldDigit s m) (state : State s cs neg places i)
    (value : Carry s z) (room : cs.length < 128) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ At n textpc%L.fieldPut_16 t u ∧
      State t ((z%10).digitChar::cs) neg places (i+1) ∧ Carry t (z/10) ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+8) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,fr,step,digit,left⟩ := extract value state.ten
  have path := step.add (steps% L.fieldPut .. L.fieldPut_4 from a)
  let r := a.put .X19 (a.get .X19-1)
  let b := r.put .X0 (r.get .X0+48)
  have f : Frame a b [.X19,.X0] := (Frame.refl.put (by decide)).put (by decide)
  have keep := state.keep fr
  have ptr : b.get .X19 = .ofNat 64 (offset ((z%10).digitChar::cs)) := by
    simp [b,r,get_put,keep.ptr]
    exact dec room
  obtain ⟨byte,small⟩ := ascii (Nat.mod_lt z (by decide : 0 < 10))
  have val : CPU.byte (b.get .X0) = (z%10).digitChar.toNat.toUInt8 := by
    rw [show b.get .X0 = a.get .X0+48 by simp [b,r,get_put],digit,byte]
  obtain ⟨j,d,low,hd,kd,ed⟩ := h.walk path (gas+2)
  obtain ⟨g,rfl⟩ := splitGas j 2
  obtain ⟨y,e,fy,eq,buf,he,ke,ee⟩ := stored hd (keep.toSuffix.same f.mem) room ptr small val (g+1)
  obtain ⟨u,last,ku,eu⟩ := he.step (textstep%L.fieldPut_12 _) g
  let t := y.put .X3 (y.get .X3+1)
  have ft : Frame y t [.X3] := Frame.refl.put (by decide)
  refine ⟨g,t,u,by omega,(Scratch.frame fr).trans ((Scratch.frame f).trans (fy.trans (Scratch.frame ft))),
    last,⟨buf.same ft.mem,?_,?_,?_,?_,?_,?_⟩,left.keep ?_,kd.trans (ke.trans ku),by rw [ed,ee,eu]⟩
  · rw [ft.reg _ (by decide),eq];exact ptr
  · rw [ft.reg _ (by decide),eq,f.reg _ (by decide),keep.base]
  · rw [ft.reg _ (by decide),eq,f.reg _ (by decide),keep.sign]
  · rw [ft.reg _ (by decide),eq,f.reg _ (by decide),keep.decimal]
  · rw [ft.reg _ (by decide),eq,f.reg _ (by decide),keep.ten]
  · simp [t,get_put,eq,keep.count,BitVec.ofNat_add]
  · intro reg mem
    simp at mem
    rcases mem with rfl|rfl <;> rw [ft.reg _ (by decide),eq,f.reg _ (by decide)]

/-! Insert a decimal point when X3 reaches the requested precision. The zero-fraction case bypasses this store. -/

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
