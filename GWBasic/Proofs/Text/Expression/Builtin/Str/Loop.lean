import GWBasic.Proofs.Text.Expression.Builtin.Str.Copy

/-! The renderer supplies a nonempty digit sequence, so the first pass of the copy loop is unconditional. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Str

open Spec (Value)
open Spec.MBF
open Interactive.Entry.Packed (Normal)
open Interactive.Entry.Display (Width digits16)

variable {n k j : Nat} {x : Magnitude} {z : Int16}

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq Scratch encoded)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At Kept)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {m u : MachineState} {rs : List XReg}
  {d e : MachineData} {v : Value} {bs : List UInt8} {b : UInt8}

open Temps (ptr start position plus)
open High (HasByte writeByte)
open Interactive.Entry.Reader (chars char_code)


theorem loop {s : CPU.State} {j : Nat} {m : MachineState} (h : At (n+1) textpc%L.copyDigitsText s m) (span : Copy s m.data n b bs j)
    (lt : j < bs.length) (gas : Nat) :
    ∃ t u, Frame s t regs ∧ At (n+1) textpc%L.functionDone t u ∧
      Filled u.data n b bs bs.length ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+6*(bs.length-j)+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let g := gas+6*(bs.length-(j+1))+1
  obtain ⟨r,a,fr,hr,next,ka,ea⟩ := copy h span lt g
  rw [show gas+6*(bs.length-j)+1 = g+6 by unfold g;omega,ea]
  by_cases more : j+1 < bs.length
  · rw [ite_eq_left more] at hr
    obtain ⟨t,u,ft,last,fill,ku,eu⟩ := loop hr next more gas
    exact ⟨t,u,fr.trans ft,last,fill,ka.trans ku,eu⟩
  · rw [ite_eq_right more] at hr
    rw [show g = gas+1 by unfold g;omega]
    obtain ⟨u,last,k,eq⟩ := hr.step (textstep%L.copyDigitsText_24 r) gas
    have fill := next.filled.keep k
    rw [show j+1 = bs.length by omega] at fill
    exact ⟨r,u,fr,last,fill,ka.trans (.upper k),eq⟩
termination_by bs.length-j

end GWBasic.Proofs.Text.Expression.Builtin.Str
