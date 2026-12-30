import GWBasic.Proofs.Text.Print.Values
import GWBasic.Proofs.Interactive.Format.Put
import GWBasic.Proofs.Interactive.Print.Width

/-! Integers use the decimal power in X21. The floating formatter leaves its magnitude in the scratch buffer. Both representations survive the margin check. -/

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


inductive Ready (s : CPU.State) : String → Prop where
  | integer {n k : Nat} (kind : s.get .X15 = 2) (small : n ≤ 65535)
      (w : Entry.Display.Width n k) (bound : k ≤ 4) (val : s.get .X16 = .ofNat 64 n)
      (power : s.get .X21 = .ofNat 64 (10^k)) : Ready s (toString n)
  | float {str : String} (kind : s.get .X15 ≠ 2) (out : Format.Output false str s) : Ready s str

theorem Ready.length (h : Ready s x) : x.length ≤ 21 := by
  cases h with
  | integer _ _ w bound => rw [w.count]; omega
  | float _ out => rw [← Entry.Flow.Printing.count out.print]; exact out.bound

theorem Ready.printable (h : Ready s x) : Printable (encoded x) := by
  cases h with
  | integer _ small => exact Entry.Display.unsigned_printable _ small
  | float _ out => exact out.print

abbrev needed : List XReg := [.X15,.X16,.X21,.X19,.X3]

theorem Ready.keep (h : Ready s x) (fr : Frame s t rs)
    (keep : ∀ r ∈ needed, r ∉ rs := by decide) : Ready t x := by
  cases h with
  | integer code small w bound val power =>
    exact .integer ((fr.reg _ (keep _ (by decide))).trans code) small w bound
      ((fr.reg _ (keep _ (by decide))).trans val) ((fr.reg _ (keep _ (by decide))).trans power)
  | float code out =>
    exact .float (by rw [fr.reg _ (keep _ (by decide))]; exact code)
      (out.frame fr (fun r hr => keep r (by simp [needed] at hr ⊢; grind)))

theorem asciiOutput (pr : Printable (encoded x)) : rendered x.toList = encoded x := by
  have eq : String.ofList (Entry.Reader.chars (encoded x)) = x := by
    apply String.toByteArray_inj.mp
    exact ByteArray.ext (Array.toList_inj.mp (Entry.Flow.Printing.asciiString pr))
  suffices ∀ bs, Printable bs → (Entry.Reader.chars bs).map displayChar = Entry.Reader.chars bs by
    rw [rendered,←eq,String.toList_ofList,this _ pr,eq]
  intro bs p
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have small : (Char.ofNat b.toNat).toNat < 128 := by rw [Entry.Reader.char_code];have := p b (by simp);omega
    change (Char.ofNat b.toNat :: Entry.Reader.chars bs).map _ = _
    rw [List.map_cons,ih (fun c h => p c (by simp [h])),displayChar,ite_eq_left small]
    rfl

theorem textOutput (h : Ready s v.magnitudeText) : rendered v.text.toList = encoded v.text := by
  apply asciiOutput
  rw [Value.text,Entry.encoded_append,Entry.encoded_append]
  exact ((show Printable (encoded (if v.negative then "-" else " ")) by
    split <;> unfold Printable <;> decide).append h.printable).append (by unfold Printable; decide)

end GWBasic.Proofs.Text.Print
