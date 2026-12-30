import GWBasic.Proofs.Text.Print.Keywords

/-! The value tag selects string or numeric output. Both return to the same item boundary with the new cursor column. -/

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
variable {steps : List Nat} {raw tail : Code} {trailing : Bool} {v : Datum}


verify_text L.item .. L.item_64

def Numbers : Prop :=
  ∀ {w env shadow r loc lines stop n xs s m v},
    (h : Focus w env shadow r loc lines stop n xs textpc%L.item_48 s m) →
    Entry.Packed.Holds s v → ∀ gas : Nat,
    ∃ g t u, gas ≤ g ∧ Focus w
      (moved env env.width v.text.length (Width.range (Terminal.widthOf h.active.saved.persistent)))
      shadow r loc lines stop n xs textpc%L.itemEnd t u ∧
      Console.cycle .terminal (gas+8203) (.running none m) = output (beforeRow env.width env.column v.text.length)
        (output (rendered v.text.toList) (Console.cycle .terminal g (.running none u)))

theorem display (numbers : Numbers)
    (h : Focus w env shadow r loc lines stop n xs textpc%L.item_40 s m)
    (val : Expression.Returned s m.data v) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Focus w
      (moved env env.width (textOf v).length (Width.range (Terminal.widthOf h.active.saved.persistent)))
      shadow r loc lines stop n xs textpc%L.itemEnd t u ∧
      Console.cycle .terminal (gas+8205) (.running none m) = output (beforeRow env.width env.column (textOf v).length)
        (output (rendered (textOf v).toList) (Console.cycle .terminal g (.running none u))) := by
  let a := compared s .X15 1
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.item_40 _) (gas+8204)
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.item_44 a) (gas+8203)
  have f : Frame s a [] := Frame.refl.cmp
  have ready := h.move f hd (kb.trans kd)
  rw [eb,ed]
  cases val with
  | num held =>
    have no : ¬ a.equal = true := by
      simp only [a,compared_eq,held.width_eq]
      cases Spec.Value.kind _ <;> decide
    rw [ite_eq_right no] at ready
    exact numbers ready (held.frame f) gas
  | str tag slot =>
    rw [ite_eq_left (show a.equal = true by simp [a,compared_eq,tag])] at ready
    exact printText ready ((f.reg _ (by decide)).trans tag)
      (by rw [f.reg _ (by decide)];exact slot.keep (kb.trans kd)) gas

theorem readValue (numbers : Numbers) (ih : ListOK P steps)
    (h : Focus w env shadow r loc lines stop n xs textpc%L.item_36 s m)
    (fit : (args xs).length ≤ steps.length + 1) (enough : cost xs ≤ gas+400) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w (args xs))
      (value w env.width steps loc (Evaluation.resume loc lines (rest xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  apply readItem h h.input.spaces pending _ (dst:=textpc%L.item_40) (textstep%L.item_36 _) enough
  intro e ys t u count d g used top result wide pay
  obtain ⟨j,rfl⟩ := splitGas g 8205
  obtain ⟨l,a,b,low,done,eq⟩ := display numbers (Evaluation.focus top) result.result j
  rw [eq,←wide,←used.next,value,row]
  exact Entry.output_match _ (Entry.output_match _ (ih false done (by have := used.shorter;omega)
    pending (by omega)))

end GWBasic.Proofs.Text.Print
