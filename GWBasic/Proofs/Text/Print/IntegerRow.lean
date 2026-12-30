import GWBasic.Proofs.Text.Print.Measure

/-! The device_integer hook serves the file interpreter. Its terminal specialization is a silent return, whether or not a numeric item occupies the entire line. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Control.Path (exec more)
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
open Entry.Scan.Extended hiding exec more
open Entry.Packed (Holds signWord)
open Entry.Display (Printable)
open Expression (Path Stack)
open Spec.MBF (Precision unpack render)


verify_text L.checkIntegerRow .. L.numberSpace_8
verify_text L.device_integer .. L.device_integer

private def rowCases : List Entry.Test.Case :=
  [⟨.eq,0,textpc%L.integerRow⟩,⟨.eq,39,textpc%L.integerRow⟩,⟨.ne,58,textpc%L.padding⟩]

private theorem rowTests : Entry.Test.Checks exec .X1 textpc%L.integerRow textpc%L.checkIntegerRow_16 rowCases := by
  text_chain L.checkIntegerRow_16 to L.integerRow

private theorem checkRow (s : CPU.State) :
    ∃ t, Path 12 textpc%L.checkIntegerRow s textpc%L.padding t ∧ Frame s t [.X30] := by
  let a := compared (compared s .X13 0) .X3 0
  have p := steps% L.checkIntegerRow .. L.checkIntegerRow_4 from s
  split at p
  · exact ⟨_,p.extend (by decide),Frame.refl.cmp⟩
  have q := steps% L.checkIntegerRow_8 .. L.checkIntegerRow_12 from (compared s .X13 0)
  split at q
  · exact ⟨_,(p.add q).extend (by decide),Frame.refl.cmp.cmp⟩
  obtain ⟨t,kept,run⟩ := Path.test rowTests a
  have fr : Frame s t [.X30] := Frame.refl.cmp.cmp.trans (kept.weaken (by decide))
  have choices : Entry.Test.select textpc%L.integerRow (a.get .X1) rowCases = textpc%L.padding ∨
      Entry.Test.select textpc%L.integerRow (a.get .X1) rowCases = textpc%L.integerRow := by
    simp only [Entry.Test.select,rowCases];repeat' first | split | simp
  rcases choices with eq | eq
  · rw [eq] at run
    exact ⟨t,((p.add q).add run).extend (by decide),fr⟩
  rw [eq] at run
  let b := t.put .X30 textpc%L.padding
  have link : CPU.returnPC b .X30 = textpc%L.padding := by simp [CPU.returnPC,b,get_put];rfl
  have last := Path.step (textstep%L.device_integer b)
  rw [link] at last
  exact ⟨b,(((p.add q).add run).add (.step (textstep%L.integerRow t))).add last,fr.put (by decide)⟩

theorem cells (v : Value) : v.text.length = v.magnitudeText.length + 2 := by
  rw [Value.text,String.length_append,String.length_append]
  have one : (if v.negative then "-" else " ").length = 1 := by split <;> rfl
  rw [one,show " ".length = 1 by rfl]
  omega

theorem prepare (val : Holds s v) :
    ∃ t, Path 2682 textpc%L.item_48 s textpc%L.padding_4 t ∧
      Scratch 65408 s t Format.saved ∧ Ready t v.magnitudeText ∧ t.get .X6 = .ofNat 64 v.text.length := by
  obtain ⟨a,step,fr,ready,len⟩ := measure val
  obtain ⟨b,run,fb⟩ := checkRow a
  let t := b.put .X6 (b.get .X6 + 2)
  have f : Frame a t [.X30,.X6] := (fb.weaken (by decide)).put (by decide)
  refine ⟨t,(step.add run).add (.step (textstep%L.padding _)),fr.trans (Scratch.frame f),ready.keep f,?_⟩
  simp [t,get_put,fb.reg .X6 (by decide),len,cells,BitVec.ofNat_add]

end GWBasic.Proofs.Text.Print
