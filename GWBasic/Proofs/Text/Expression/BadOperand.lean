import GWBasic.Proofs.Text.Expression.Reject

/-! Any non-numeric token that reaches the scalar entry here is
outside the uppercase name range. Both comparisons lead to syntax. -/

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

variable {st : Stack} {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}

namespace Number

open Interactive.Entry.Store (Text)
open Spec (NumericType Value)
open Interactive.Entry (leading afterSpaces)
open Control.Reference (keep)
open Temps (At Count Kept Init)

variable {v : Value}

namespace Reject

open Control.Path (exec more)
open Interactive.Entry hiding exec more
open Spec.Session (perform)

verify_text L.variable .. L.variable
verify_text L.scalar .. L.scalar_12

private def tests : List Test.Case :=
  [⟨.lt,65,textpc%L.syntax⟩,⟨.ge,91,textpc%L.syntax⟩]

private theorem checks : Test.Checks exec .X1 textpc%L.scalar_16 textpc%L.scalar tests := by
  text_chain L.scalar to L.scalar_16

private theorem target : ∀ b : UInt8, Primary.kind b = .number →
    Test.select textpc%L.scalar_16 (CPU.widen b) tests = textpc%L.syntax := by decide +kernel

theorem path {b : UInt8} (h : At n textpc%L.variable s m) (ch : s.get .X1 = CPU.widen b)
    (test : Primary.kind b = .number) (gas : Nat) :
    ∃ k t u, gas ≤ k ∧ Frame s t [.X30] ∧ At n textpc%L.syntax t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal k (.running none u) := by
  obtain ⟨v,a,ua,r1⟩ := h.step (textstep%L.variable s) (gas+4)
  have f : Frame s (s.put .X30 textpc%L.variable_4) [.X30] := Frame.refl.put (by decide)
  obtain ⟨t,fr,p⟩ := Path.test checks (s.put .X30 textpc%L.variable_4)
  rw [f.reg _ (by decide),ch,target b test] at p
  obtain ⟨k,u,le,atT,upper,r2⟩ := a.walk p gas
  exact ⟨k,t,u,le,f.trans (fr.weaken (by decide)),atT,ua.trans upper,r1.trans r2⟩

theorem correct {fuel : Nat} (repair : Correction P) (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n xs (route (head xs)) s m)
    (kind : Primary.kind (head xs) = .number) (skip : Unary.start (head xs) = textpc%L.unary_48)
    (bad : route (head xs) = textpc%L.variable) (enough : budget st xs ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.primary w (fuel+1) (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  unfold budget at enough
  rw [bad] at h
  obtain ⟨g,rfl⟩ := splitGas gas 5
  obtain ⟨j,t,u,le,fr,arrive,kept,eq⟩ := path h.machine h.cursor.head kind g
  rw [eq,source h.input fuel kind skip bad]
  exact (h.move fr arrive kept).active.syntaxError repair pending (by omega)

end Reject

end Number


end GWBasic.Proofs.Text.Expression
