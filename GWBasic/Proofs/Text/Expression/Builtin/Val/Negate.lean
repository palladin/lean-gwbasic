import GWBasic.Proofs.Text.Expression.Builtin.Val.Stash
import GWBasic.Proofs.Interactive.Conversion.Negate

/-! valDone flips the sign of a nonzero decimal only. A negative Int16 minimum can arise only through an unsigned radix input. -/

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


open Entry.Scan.Extended.Conversion (flipSign isZero)

verify_text L.valDone_12 .. L.valDone_24

theorem negate (h : At n textpc%L.valDone_12 s m)
    (word : s.get .X0 = minusWord neg) (held : Holds s v)
    (small : neg = true → v ≠ .integer (-32768)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X23] ∧ At n textpc%L.functionDone t u ∧
      Holds t (if neg then v.negate else v) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,ha,ka,ea⟩ := h.branch false .X0 "functionDone" textpc%L.functionDone (gas+3)
  rw [word] at ha
  cases neg with
  | false =>
    rw [ite_eq_left (by decide)] at ha
    exact ⟨_,s,a,by omega,.refl,ha,held,ka,ea⟩
  | true =>
    rw [ite_eq_right (by decide)] at ha
    obtain ⟨d,hd,kd,ed⟩ := ha.branch false .X17 "functionDone" textpc%L.functionDone (gas+2)
    by_cases zero : s.get .X17 = 0
    · rw [ite_eq_left (by rw [zero];decide)] at hd
      rw [ite_eq_left rfl,isZero held zero]
      exact ⟨gas+2,s,d,by omega,.refl,hd,held,ka.trans kd,ea.trans ed⟩
    rw [ite_eq_right (by simp [Control.ZeroBranch.take];exact zero)] at hd
    let t := s.put .X23 (s.get .X23 ^^^ 1)
    have fr : Frame s t [.X23] := Frame.refl.put (by decide)
    have sign : t.get .X23 = 1 - s.get .X23 := by
      rw [get_put,ite_eq_left rfl,held.1]
      cases v.negative <;> rfl
    obtain ⟨b,hb,kb,eb⟩ := hd.step (textstep%L.valDone_20 s) (gas+1)
    obtain ⟨u,last,k,eq⟩ := hb.step (textstep%L.valDone_24 t) gas
    exact ⟨gas,t,u,Nat.le_refl _,fr,last,flipSign held zero (small rfl) (fr.weaken (by decide)) sign,
      ka.trans (kd.trans (kb.trans k)),ea.trans (ed.trans (eb.trans eq))⟩

end GWBasic.Proofs.Text.Expression.Builtin.Val
