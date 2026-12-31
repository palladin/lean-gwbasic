import GWBasic.Proofs.Text.Expression.Builtin.Floor.Shift

namespace GWBasic.Proofs.Text.Expression.Builtin.Floor

open Spec (Value)
open Spec.MBF
open Interactive.Entry
open Core AArch64 Interactive
open Interactive.Entry.Packed (Holds)
open Kraken.AArch64 (MachineState XReg)
open Temps (At)

variable {p : Precision} {x : Magnitude} {neg : Bool} {j n bits : Nat} {s t : CPU.State}
  {pc dst : Int64} {gas : Nat} {m u : MachineState} {rs : List XReg}

/-! The sign check distinguishes truncation, exact negative values and negative fractions. -/

theorem shifted (h : Data p x neg) (r : Registers p x neg s) (lo : 129 ≤ x.e) (hi : x.e < scale p)
    (value : (s.get .X20).toNat = scale p) :
    Route p x neg 7 textpc%L.floorShift_16 s := by
  obtain ⟨q,fq,bits,quot,path⟩ := move h r lo hi value
  have regsQ := r.keep fq
  have br := extendStep path (textstep%L.floorShift_24 q)
  cases neg with
  | false =>
    rw [regsQ.sign,ite_eq_left (by decide)] at br
    exact ⟨_,q,fq,.pack regsQ hi (by simp [whole,quot]),br.extend (by decide)⟩
  | true =>
    rw [regsQ.sign,ite_eq_right (by decide)] at br
    obtain ⟨t,ft,cond⟩ := compare h regsQ lo hi bits quot
    have rr := regsQ.keep ft
    have all := fq.trans (ft.weaken (by decide))
    by_cases exactInt : x.m % 2^shift p x = 0
    · rw [ite_eq_left exactInt] at cond
      have same : rounded p x true = x := by
        rw [below h hi]
        simp only [whole,exactInt,bne_self_eq_false,Bool.and_false,Bool.false_eq_true,ite_false,Nat.add_zero]
        exact reassemble h lo hi exactInt
      exact ⟨_,t,all,.direct (by rw [same];exact rr),(br.add cond).extend (by decide)⟩
    rw [ite_eq_right exactInt] at cond
    have run := extendStep (br.add cond) (textstep%L.floorShift_40 t)
    have wholeEq : whole p x true = x.m / 2^shift p x + 1 := by simp [whole,exactInt]
    have bound := h.bound hi
    have copy : (t.get .X19).toNat = x.m / 2^shift p x := by
      rw [ft.reg _ (by decide),quot]
    refine ⟨_,_,all.put (by decide),.pack (rr.keep (Frame.refl.put (rs := regs) (by decide))) hi ?_,run⟩
    rw [get_put,ite_eq_left rfl,BitVec.toNat_add,copy,show (1 : Word).toNat = 1 from rfl,←wholeEq,Nat.mod_eq_of_lt bound]

theorem route (h : Data p x neg) (r : Registers p x neg s) (value : (s.get .X20).toNat = scale p) :
    Route p x neg 11 textpc%L.floorShift s := by
  have expo := upto h r
  let q := compared s .X14 (s.get .X20 <<< 0)
  have fq : Frame s q regs := Frame.refl.cmp
  have top : q.ge = true ↔ (scale p : Int) ≤ x.e := by
    have := h.exponent
    unfold q
    rw [compared_ge,decide_eq_true_eq,BitVec.le_def,BitVec.shiftLeft_zero,value,expo]
    omega
  have br := steps% L.floorShift .. L.floorShift_4 from s
  by_cases large : (scale p : Int) ≤ x.e
  · rw [ite_eq_left (top.mpr large)] at br
    have same : rounded p x neg = x := by
      rw [rounded,ite_eq_left (by unfold scale at large;omega)]
    exact ⟨_,q,fq,.direct (by rw [same];exact r.keep fq),br.extend (by decide)⟩
  rw [ite_eq_right (mt top.mp large)] at br
  let t := compared q .X14 129
  have ft : Frame s t [] := Frame.refl.cmp.cmp
  have low : (!t.ge) = true ↔ x.e < 129 := by
    unfold t
    rw [compared_ge,fq.reg _ (by decide),Bool.not_eq_true',decide_eq_false_iff_not,
      BitVec.le_def,expo]
    change ¬129 ≤ x.e.toNat ↔ _
    omega
  have run := br.add (steps% L.floorShift_8 .. L.floorShift_12 from q)
  by_cases small : x.e < 129
  · rw [ite_eq_left (low.mpr small)] at run
    exact ⟨_,t,ft.weaken (by decide),.small (r.keep ft) small,run.extend (by decide)⟩
  rw [ite_eq_right (mt low.mp small)] at run
  obtain ⟨dst,u,fu,done,path⟩ := shifted h (r.keep ft) (by omega) (by omega)
    (by rw [ft.reg _ (by decide),value])
  exact ⟨dst,u,(ft.weaken (by decide)).trans fu,done,run.add path⟩

/-! Carry the integral magnitude through the shared normalise subroutine and back to the function epilogue. -/

verify_text L.floorPack .. L.floorPack_12
verify_text L.floorSmall .. L.floorSmall_12

abbrev changes : List XReg := [.X30,.X0,.X14,.X17,.X19,.X20,.X21,.X22]

def Result (p : Precision) (x : Magnitude) (neg : Bool) (bound gas : Nat) (m : MachineState) (s : CPU.State) (n : Nat) :=
  ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n textpc%L.functionDone t u ∧
    Registers p (rounded p x neg) neg t ∧ CPU.PreservesUpper m.data u.data ∧
    Console.cycle .terminal (gas+bound) (.running none m) = Console.cycle .terminal g (.running none u)

theorem normalize (h : At n pc s m) (data : Data p x neg) (r : Registers p x neg s)
    (hi : x.e < scale p) (a : XReg) (value : (s.get a).toNat = whole p x neg)
    (path : Path 3 pc s textpc%L.normalise
      (((s.put .X17 (s.get a)).put .X21 0).put .X30 dst.toUInt64.toBitVec))
    (back : ∀ q, Block.atInstruction dst q = .ok (.internal,located textpc%L.functionDone q))
    (gas : Nat) (cut : Scan.Extended.region.cut dst = true := by decide +kernel)
    (plain : dst ≠ ImageIndex.pollPC := by decide +kernel) : Result p x neg 346 gas m s n := by
  let q := ((s.put .X17 (s.get a)).put .X21 0).put .X30 dst.toUInt64.toBitVec
  have fq : Frame s q changes := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  have link : CPU.returnPC q .X30 = dst := by unfold CPU.returnPC q;rw [get_put,ite_eq_left rfl]
  obtain ⟨l,b,le,hb,kb,xb⟩ := h.walk path (gas+343)
  obtain ⟨j,rfl⟩ := splitGas l 342
  obtain ⟨g,t,le',run,ft,num⟩ := Scan.Extended.Conversion.fromLow
    ((fq.reg _ (by decide)).trans r.number.code) (by simp [q,get_put])
    (show (q.get .X17).toNat = whole p x neg by simp [q,get_put,value]) j
  rw [link] at run
  obtain ⟨d,hd,kd,xd⟩ := scanned hb run cut
  obtain ⟨z,rfl⟩ := splitGas g 1
  obtain ⟨u,last',ku,eq⟩ := hd.step (back t) z plain
  have all := fq.trans (ft.weaken (by decide))
  refine ⟨z,t,u,by omega,all,last',?_,
    kb.trans (kd.trans ku),xb.trans (xd.trans eq)⟩
  rw [below data hi]
  exact ⟨num,(all.reg _ (by decide)).trans r.sign⟩

theorem finish (h : At n pc s m) (data : Data p x neg) (exit : Exit p x neg pc s) (gas : Nat) :
    Result p x neg 346 gas m s n := by
  cases exit with
  | direct r => exact ⟨gas+346,s,m,by omega,.refl,h,r,.refl _,rfl⟩
  | pack r hi val =>
    exact normalize h data r hi .X19 val (dst := textpc%L.floorPack_12)
      (steps% L.floorPack .. L.floorPack_8 from s) (fun q => textstep%L.floorPack_12 q) gas
  | small r lo =>
    have hi : x.e < scale p := by unfold scale;omega
    exact normalize h data r hi .X23 (by rw [r.sign,tiny data lo]) (dst := textpc%L.floorSmall_12)
      (steps% L.floorSmall .. L.floorSmall_8 from s) (fun q => textstep%L.floorSmall_12 q) gas

theorem floating (h : At n textpc%L.floorShift s m) (data : Data p x neg) (r : Registers p x neg s)
    (value : (s.get .X20).toNat = scale p) (gas : Nat) : Result p x neg 357 gas m s n := by
  obtain ⟨pc,a,fa,exit,path⟩ := route data r value
  obtain ⟨l,b,le,hb,kb,xb⟩ := h.walk path (gas+346)
  obtain ⟨j,rfl⟩ := splitGas l 346
  obtain ⟨g,t,u,le',ft,last',result,ku,eq⟩ := finish hb data exit j
  exact ⟨g,t,u,by omega,(fa.weaken (by decide)).trans ft,last',result,kb.trans ku,xb.trans eq⟩

/-! Check the numeric type tags and select the MBF exponent cutoff for each precision. -/

verify_text L.floorValue .. L.floorValue_28

theorem number {v : Value} (held : Holds s v) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.floorValue s
      (if v.kind = .integer then textpc%L.functionDone else textpc%L.floorValue_16) t := by
  let q := compared s .X15 1
  let t := compared q .X15 2
  have num : q.equal ≠ true := by
    unfold q
    rw [compared_eq,held.width_eq]
    cases v.kind <;> decide
  have int : t.equal = true ↔ v.kind = .integer := by
    unfold t q
    rw [compared_eq,get_compared,held.width_eq]
    cases v.kind <;> decide
  have check := steps% L.floorValue .. L.floorValue_4 from s
  rw [ite_eq_right num] at check
  have run := check.add (steps% L.floorValue_8 .. L.floorValue_12 from q)
  unfold t at int
  simp only [int] at run
  exact ⟨t,Frame.refl.cmp.cmp,run⟩

theorem choose (r : Registers p x neg s) :
    ∃ t, Frame s t regs ∧ (t.get .X20).toNat = scale p ∧ Path 4 textpc%L.floorValue_16 s textpc%L.floorShift t := by
  let q := compared (s.put .X20 160) .X15 4
  have fr : Frame s q regs := (Frame.refl.put (by decide)).cmp
  have test : q.equal = true ↔ p = .single := by
    unfold q
    rw [compared_eq,get_put,ite_eq_right (by decide),r.number.code]
    cases p <;> decide
  have run := steps% L.floorValue_16 .. L.floorValue_24 from s
  cases p with
  | single =>
    rw [ite_eq_left (test.mpr rfl)] at run
    exact ⟨q,fr,by simp [q,get_compared,get_put];rfl,run.extend (by decide)⟩
  | double =>
    rw [ite_eq_right (mt test.mp (by decide))] at run
    exact ⟨q.put .X20 192,fr.put (by decide),by rw [get_put,ite_eq_left rfl];rfl,
      extendStep run (textstep%L.floorValue_28 q)⟩

theorem numeric {v : Value} (h : At n textpc%L.floorValue s m) (held : Holds s v) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n textpc%L.functionDone t u ∧ Holds t v.floor ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+365) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,fa,path⟩ := number held
  by_cases int : v.kind = .integer
  · rw [ite_eq_left int] at path
    obtain ⟨g,u,le,last',ku,eq⟩ := h.walk path (gas+361)
    have same : v.floor = v := by
      cases v with
      | integer z => rfl
      | single | double => cases int
    rw [same]
    exact ⟨g,a,u,by omega,fa.weaken (by decide),last',held.frame fa,ku,eq⟩
  rw [ite_eq_right int] at path
  have data : Data (precision v.kind v.kind) (magnitude v) v.negative := by
    cases v with
    | integer => contradiction
    | single f => exact unpacked (p := .single) (bits := f.bits.toNat) f.bits.toNat_lt
    | double f => exact unpacked (p := .double) (bits := f.bits.toNat) f.bits.toNat_lt
  have r : Registers (precision v.kind v.kind) (magnitude v) v.negative a := by
    cases v with
    | integer => contradiction
    | single f | double f => exact ⟨(held.frame fa).2,(held.frame fa).1⟩
  obtain ⟨q,fq,value,more⟩ := choose r
  obtain ⟨l,b,le,hb,kb,xb⟩ := h.walk (path.add more) (gas+357)
  obtain ⟨j,rfl⟩ := splitGas l 357
  obtain ⟨g,t,u,le',ft,last',result,ku,eq⟩ := floating hb data (r.keep fq) value j
  exact ⟨g,t,u,by omega,((fa.weaken (by decide)).trans (fq.weaken (by decide))).trans ft,
    last',spec int result,kb.trans ku,xb.trans eq⟩

end GWBasic.Proofs.Text.Expression.Builtin.Floor
