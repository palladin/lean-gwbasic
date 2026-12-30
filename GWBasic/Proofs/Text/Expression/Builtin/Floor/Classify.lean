import GWBasic.Proofs.Text.Expression.Builtin.Floor.Pack

/-! Check the numeric type tags and select the MBF exponent cutoff for each precision. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Floor

open Spec (Value)
open Spec.MBF
open Interactive.Entry
open Interactive.Entry.Packed (Normal Storable storable_unpack)

variable {p : Precision} {x : Magnitude} {neg : Bool} {j k n bits : Nat}

open Core AArch64 Interactive
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState XReg)
open Temps (At)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {m u : MachineState} {rs : List XReg}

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
