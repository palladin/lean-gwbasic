import GWBasic.Proofs.Text.Print.IntegerRow

/-! The leading sign cell is a minus or a space. The final space advances the cursor to the reserved position. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Entry.Extended.Diagnostic (Message exec more)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg}
open Expression.Temps (At)
open High (HasByte)

variable {d e : MachineData} {p q : Word} {cs ds : List Char} {c : Char} {x : String}
open Spec.Session (perform)
open Terminal (Width)
variable {cols col len : Nat} {loc : Option Nat} {k : Action.Done Unit}
open Expression (StringAt address)
open Evaluation (Focus)
open Spec (Code Datum Value)
open Statement (Fragment)
variable {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line}
  {stop : Nat} {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
open Entry.Flow (head packed size)
open Expression (args rest budget Input Success Top Consumed)
open Expression.Temps (skipCost)
open Spec (spaces)
open Spec.Session (lift)
variable {steps : List Nat} {raw tail : Code} {trailing : Bool} {v : Value}

open Entry (Scratch get_compared)
open Entry.Scan.Extended hiding exec more Message
open Entry.Packed (Holds signWord)
open Entry.Display (Printable)
open Expression (Path Stack)
open Spec.MBF (Precision unpack render)


private theorem writeSign (val : s.get .X0 = CPU.widen b) :
    ∃ t, exec 2 textpc%L.writeSign s = output [b] (exec 0 textpc%L.writeSign_4 t) ∧ Frame s t [.X0,.X30] := by
  let a := s.put .X30 textpc%L.writeSign_4
  have fr : Frame s a [.X30] := Frame.refl.put (by decide)
  have link : CPU.returnPC a .X30 = textpc%L.writeSign_4 := by simp [CPU.returnPC,a,get_put];rfl
  have ch : CPU.byte (a.get .X0) = b := by rw [fr.reg _ (by decide),val];simp [CPU.byte,CPU.widen]
  rw [more (textstep%L.writeSign _)]
  refine ⟨a,?_,fr.weaken (by decide)⟩
  unfold exec
  rw [Block.put _ _ (by decide +kernel),ch,link]
  rfl

theorem sign {neg : Bool} (val : s.get .X23 = signWord neg) :
    ∃ k t, k ≤ 6 ∧ exec k textpc%L.padding_8 s = output (encoded (if neg then "-" else " "))
      (exec 0 textpc%L.writeSign_4 t) ∧ Frame s t [.X0,.X30] := by
  let a := compared (s.put .X0 32) .X23 0
  have fr : Frame s a [.X0,.X30] := (Frame.refl.put (by decide)).cmp
  cases neg with
  | false =>
    obtain ⟨t,run,ft⟩ := writeSign (s:=a) (b:=32) (by simp [a,get_compared,get_put];rfl)
    refine ⟨5,t,by decide,?_,fr.trans ft⟩
    rw [more (textstep%L.padding_8 _),more (textstep%L.padding_12 _),more (textstep%L.padding_16 _),
      ite_eq_left (by simp [compared_eq,get_put,val,signWord])]
    exact run
  | true =>
    obtain ⟨t,run,ft⟩ := writeSign (s:=a.put .X0 45) (b:=45) (by simp [get_put];rfl)
    refine ⟨6,t,by decide,?_,(fr.put (by decide)).trans ft⟩
    rw [more (textstep%L.padding_8 _),more (textstep%L.padding_12 _),more (textstep%L.padding_16 _),
      ite_eq_right (by simp [compared_eq,get_put,val,signWord]),more (textstep%L.padding_20 _)]
    exact run

private theorem space : Message textpc%L.numberSpace textpc%L.numberSpace_8 [32] := by emit_text_bytes

theorem finalSpace (s : CPU.State) :
    ∃ t, exec 4 textpc%L.numberSpace s = output [32] (exec 0 textpc%L.itemEnd t) ∧ Frame s t [.X0,.X30] := by
  obtain ⟨t,fr,run⟩ := space s 1
  rw [more (textstep%L.numberSpace_8 _)] at run
  exact ⟨t,run,fr⟩

end GWBasic.Proofs.Text.Print
