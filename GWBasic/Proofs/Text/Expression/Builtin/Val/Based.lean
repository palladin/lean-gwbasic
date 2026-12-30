import GWBasic.Proofs.Text.Expression.Builtin.Val.Accumulate

/-! Read the longest acceptable prefix. The terminating zero and an out-of-base digit both stop the scan. -/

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


theorem fetch (bs : List UInt8) (h : At n textpc%L.valueBased s m)
    (data : Acc s base acc) (src : Remaining s j bs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t testRegs ∧ At n (digitPC base (bs.headD 0)) t u ∧
      (∀ a, decode base (bs.headD 0) = some a → t.get .X19 = BitVec.ofNat 64 a ∧ a < base) ∧
      CPU.PreservesUpper m.data u.data ∧ cycle (gas+11) m = cycle g u := by
  have fit := src.bound
  obtain ⟨a,ha,ka,ea⟩ := Binary.lowLoad (reg:=.X0) h src.index (by omega) src.first (gas+10)
  let q := s.put .X0 (CPU.widen (bs.headD 0))
  have fq : Frame s q testRegs := Frame.refl.put (by decide)
  obtain ⟨t,path,ft,next⟩ := check (s:=q) (b:=bs.headD 0)
    (by rw [get_put,ite_eq_left rfl]) ((fq.reg _ (by decide)).trans data.radix) data.valid
  obtain ⟨g,u,le,last,ku,eu⟩ := ha.walk path gas
  exact ⟨g,t,u,le,fq.trans ft,last,next,ka.trans ku,ea.trans eu⟩

theorem based (bs : List UInt8) (h : At n textpc%L.valueBased s m)
    (data : Acc s base acc) (src : Remaining s j bs)
    (fuel : need+16*bs.length+16 ≤ gas) : Parsed n need gas s m false (fromBase base acc bs) := by
  induction bs generalizing j acc gas s m
  all_goals
    obtain ⟨k,rfl⟩ := splitGas gas 11
    obtain ⟨g,t,u,le,fr,last,next,ku,eu⟩ := fetch _ h data src k
    refine Parsed.pre (j:=g) ?_ (.frame fr) ku eu
    have regs := data.keep fr
    have bound := data.fit
    unfold digitPC at last
  case nil =>
    have zero : decode base 0 = none := by rcases data.valid with rfl|rfl <;> decide +kernel
    change At n (if (decode base 0).isSome then _ else _) t u at last
    rw [zero,ite_eq_right (by decide)] at last
    have empty : fromBase base acc [] = pure (.integer acc.toInt16) := by
      unfold fromBase
      rw [show magnitude base acc [] = acc from rfl,ite_eq_right (by omega)]
    rw [empty]
    exact word last regs (by simp at fuel;omega)
  case cons b bs ih =>
    rw [List.length_cons] at fuel
    have clean : b ≠ 32 := fun eq => src.noSpace (by simp [eq])
    change At n (if (decode base b).isSome then _ else _) t u at last
    cases digit : decode base b with
    | none =>
      rw [digit,ite_eq_right (by decide)] at last
      unfold fromBase
      rw [expand clean,digit]
      simp only [ite_eq_right (by omega : ¬acc ≥ 65536)]
      exact word last regs (by omega)
    | some a =>
      rw [digit,ite_eq_left (by rfl)] at last
      have result : fromBase base acc (b::bs) = fromBase base (acc*base+a) bs := by
        unfold fromBase
        rw [expand clean,digit]
      rw [result]
      obtain ⟨value,small⟩ := next a digit
      apply accumulate last regs (src.keep fr) value small (by omega)
      intro s m g h data src fuel
      exact ih h data src fuel

end GWBasic.Proofs.Text.Expression.Builtin.Val
