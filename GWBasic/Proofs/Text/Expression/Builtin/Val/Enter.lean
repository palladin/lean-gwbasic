import GWBasic.Proofs.Text.Expression.Builtin.Val.Header
import GWBasic.Proofs.Text.Expression.Builtin.Val.Numeric

/-! A radix prefix is accepted only before a decimal sign. Otherwise the result is zero. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Val

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq compared_ge get_write)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At)
open Spec (Value)
open Interactive.Entry.Reader (chars char_code digit)
open Spec.Expression (valBlank)

variable {s t r : CPU.State} {pc dst : Int64} {gas cost need n j k p : Nat}
  {m u : MachineState} {rs : List XReg} {d e : MachineData} {i : Word}
  {v : Value} {x : String} {bs out tail : List UInt8} {b : UInt8} {neg : Bool}

open Spec.Parser (unsigned)
variable {base acc a : Nat}


theorem radix (h : At n textpc%L.valueRadix_4 s m)
    (buf : InputAt s 0 (38::bs)) (clean : 32 ∉ bs)
    (fuel : need+16*bs.length+30 ≤ gas) :
    Parsed n need gas s m false (Spec.Expression.valRadix (chars bs)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 6
  have p := steps% L.valueRadix_4 .. L.valueRadix_24 from s
  simp only [get_put,reduceCtorEq,ite_false] at p
  obtain ⟨g,y,le,hy,ky,ey⟩ := h.walk p k
  let z := (((((s.put .X15 2).put .X17 0).put .X14 0).put .X23 0).put .X8 8).put .X2 (s.get .X2+1)
  have fz : Frame s z [.X15,.X17,.X14,.X23,.X8,.X2] := by unfold z;keep_registers
  have rem : Remaining z 1 bs := by
    have := buf.size
    rw [List.length_cons] at this
    refine ⟨by omega,((bytesAt.cons.mp buf.data).2).same fz.mem,?_,clean⟩
    simp [z,get_put,buf.pos]
  have data : Acc z 8 0 := by
    refine ⟨Or.inl rfl,?_,by decide,?_,?_,?_⟩
    all_goals simp [z,get_put]
  have fit := rem.bound
  obtain ⟨j,rfl⟩ := splitGas g 7
  obtain ⟨a,ha,ka,ea⟩ := Binary.lowLoad (reg:=.X0) hy rem.index (by decide) rem.first (j+6)
  let q := z.put .X0 (CPU.widen (bs.headD 0))
  have fq : Frame z q [.X0] := Frame.refl.put (by decide)
  obtain ⟨t,path,ft,result⟩ := select (s:=q) (b:=bs.headD 0) (by rw [get_put,ite_eq_left rfl]) (data.keep fq)
  obtain ⟨l,u,left,last,ku,eu⟩ := ha.walk path j
  have saved := (Memory.frame fz).trans ((Memory.frame fq).trans (.frame ft))
  exact (selected last result ((rem.keep fq).keep ft) (gas:=l) (by omega)).pre
    saved (ky.trans (ka.trans ku)) (ey.trans (ea.trans eu))

def parse (neg : Bool) (j : Nat) (bs : List UInt8) : Spec.Action Value :=
  if j = 0 ∧ bs.headD 0 = 38 then Spec.Expression.valRadix (chars bs.tail) else decimal neg bs

theorem dispatch (h : At n textpc%L.valueDigit s m)
    (buf : InputAt s j bs) (clean : 32 ∉ bs) (signed : j = 0 → neg = false)
    (fuel : need+786442 ≤ gas) :
    Parsed n need gas s m neg (parse neg j bs) := by
  have p := steps% L.valueDigit .. L.valueDigit_12 from s
  let q := compared ((s.put .X7 65533).put .X3 63600) .X1 38
  have fq : Frame s q [.X7,.X3] := ((Frame.refl.put (by decide)).put (by decide)).cmp
  have amp : q.equal = true ↔ bs.headD 0 = 38 := by
    unfold q
    simp only [compared_eq,get_put,reduceCtorEq,ite_false,beq_iff_eq,buf.head]
    exact (by decide +kernel : ∀ b : UInt8, CPU.widen b = 38 ↔ b = 38) _
  obtain ⟨k,rfl⟩ := splitGas gas 4
  obtain ⟨g,a,le,ha,ka,ea⟩ := h.walk p k
  refine Parsed.pre (j:=g) ?_ (.frame fq) ka ea
  have ready := buf.keep fq
  by_cases eq : bs.headD 0 = 38
  · rw [ite_eq_left (amp.mpr eq)] at ha
    obtain ⟨l,rfl⟩ := splitGas g 1
    obtain ⟨u,last,ku,eu⟩ := ha.branch true .X2 "valueZero" textpc%L.valueZero l
    refine Parsed.pre (j:=l) ?_ (.frame (Frame.refl (rs:=[]))) ku eu
    have fit := ready.size
    rw [ready.pos] at last
    cases bs with
    | nil => exact False.elim ((by decide : (0:UInt8) ≠ 38) eq)
    | cons b bs =>
      change b = 38 at eq
      subst b
      by_cases skip : j = 0
      · subst j
        rw [ite_eq_right (by decide)] at last
        rw [parse,ite_eq_left ⟨rfl,rfl⟩,signed rfl]
        rw [List.length_cons] at fit
        exact radix (bs:=bs) last ready (fun e => clean (List.mem_cons_of_mem _ e)) (by omega)
      · have nz : BitVec.ofNat 64 j ≠ 0#64 := by
          rw [ne_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat];change _ ≠ 0;omega
        rw [ite_eq_left (by simp [Control.ZeroBranch.take,nz])] at last
        rw [parse,ite_eq_right (fun p => skip p.1)]
        have no : decimal neg (38::bs) = pure (.integer 0) := by cases neg <;> rfl
        rw [no]
        exact zero last neg (by omega)
  rw [ite_eq_right (mt amp.mp eq)] at ha
  rw [parse,ite_eq_right (fun p => eq p.2)]
  exact numeric ha ready (by simp [q,get_compared,get_put]) (by simp [q,get_compared,get_put]) (by omega)

end GWBasic.Proofs.Text.Expression.Builtin.Val
