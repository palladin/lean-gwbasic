import GWBasic.Proofs.Text.Expression.Builtin.Val.Negate
import GWBasic.Proofs.Text.Expression.Calls.Load

/-! The three stack loads at valDone restore the expression cursor and line number and fetch the saved sign. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)
variable {c : Context st dst f} {target : Int64}
variable {done : Action.Done Datum} {x : String} {i : Word}


namespace Val
open Interactive.Entry (Scratch encoded)

variable {e : MachineData} {j p : Nat} {bs : List UInt8} {b : UInt8} {neg : Bool} {v : Spec.Value}


open Interactive.Entry.Scan.Extended.Decimal.Val (afterWarning)

variable {warn : Bool}

structure ReturnedFromVal (s t : CPU.State) (warn : Bool) : Prop where
  low : ∀ {i bs}, bytesAt s i bs → 256 ≤ i → i + bs.length ≤ 63600 → bytesAt t i bs
  high : ∀ {i bs}, bytesAt s i bs → 64000 ≤ i → i + bs.length ≤ 65536 → bytesAt t i bs
  reg : ∀ r ∈ [XReg.X9,.X10,.X11,.X24], t.get r = s.get r
  column : t.get .X13 = if warn then 0 else s.get .X13

theorem returned (h : Protected (afterWarning s warn) t) : ReturnedFromVal s t warn := by
  have pos := h.reg .X13 (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · cases warn <;> exact h.low
  · cases warn <;> exact h.high
  · intro r hr
    rw [h.reg r ((by decide : [XReg.X9,.X10,.X11,.X24] ⊆ Interactive.Entry.Scan.Extended.Decimal.Val.saved) hr)]
    have ne : r ≠ .X13 := by rintro rfl;contradiction
    cases warn <;> simp [afterWarning,get_put,Ne.symm ne]
  · cases warn <;> simpa [afterWarning,get_put] using pos

structure Restored (s t : CPU.State) (warn : Bool) : Prop extends ReturnedFromVal s t warn where
  look : t.get .X1 = s.get .X1
  cursor : t.get .X4 = s.get .X4
  line : t.get .X12 = s.get .X12

theorem restore (h : At n textpc%L.valDone t m) (old : Signed c s d m.data neg)
    (mem : Protected (afterWarning s warn) t) (held : Holds t v) (small : neg = true → v ≠ .integer (-32768))
    (gas : Nat) :
    ∃ g r u, gas ≤ g ∧ Restored s r warn ∧ At n textpc%L.functionDone r u ∧
      Holds r (if neg then v.negate else v) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,ha,ka,ea⟩ := Calls.two h old.sp .X1 .X4 40 old.saved.look old.saved.cursor (gas+6)
  have first := old.keep ka
  obtain ⟨b,hb,kb,eb⟩ := Calls.one ha first.sp .X12 56 first.saved.line (gas+5)
  have second := first.keep kb
  obtain ⟨y,hy,ky,ey⟩ := Calls.one hb second.sp .X0 64 second.sign (gas+4)
  let q := (((t.put .X1 (s.get .X1)).put .X4 (s.get .X4)).put .X12 (s.get .X12)).put .X0 (minusWord neg)
  have fq : Frame t q [.X0,.X1,.X4,.X12] := by unfold q;keep_registers
  obtain ⟨g,r,u,le,fr,last',val,k,eq⟩ := negate hy (neg:=neg) (by simp [get_put]) (held.frame fq) small gas
  refine ⟨g,r,u,le,⟨returned (mem.trans ((Protected.frame fq).trans (.frame fr))),?_,?_,?_⟩,last',val,
    ka.trans (kb.trans (ky.trans k)),ea.trans (eb.trans (ey.trans eq))⟩
  all_goals rw [fr.reg _ (by decide)];simp [get_put]

end Val

end Builtin

end GWBasic.Proofs.Text.Expression
