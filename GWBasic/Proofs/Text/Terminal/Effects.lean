import GWBasic.Proofs.Text.Terminal.Locate
import GWBasic.Proofs.Text.Terminal.Mode
import GWBasic.Proofs.Text.Terminal.Color
import GWBasic.Proofs.Text.Action

/-! The argument reader can allocate variables. The continuation sees the original page width and the current bindings and column. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)
open Control.Path (exec more reach)
open Interactive.Entry.Test (Case Checks)
open Evaluation (Focus)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Rest delimiter)
open Interactive.Entry (encoded encoded_append output_match)
variable {rs : List XReg} {newEnv : Runtime}
open Spec.Text (colorCode)
open Evaluation (resume)
variable {raw tail : Code} {k : Action.Done Args} {steps : List Nat}


def response (key : Setting) (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (vs : Args) :=
  match key with
  | .screen => modeResult w env pending loc lines xs vs
  | .width => widthResult w env pending loc lines xs vs
  | .color => colorResult w env pending loc lines xs (field vs 0) (field vs 1)
  | .locate => locateResult w env pending loc lines xs vs

theorem respond (h : Focus w env shadow r loc lines last n xs textpc%L.screenReady s m)
    (buf : Slots m.data key vs) (done : delimiter (head xs)) (enough : 1400227 ≤ gas) :
    Matches (Related P) (response key w env pending loc lines xs vs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 10
  obtain ⟨j,t,u,le,active,loaded,fr,eq⟩ := ready h.active buf g
  have reached := (Ending.atEnd h done).move fr active
  rw [eq]
  cases key with
  | screen => exact mode reached loaded (by omega)
  | width => exact width reached loaded (by omega)
  | color => exact color reached loaded (by omega)
  | locate => exact locate reached loaded (by omega)

def Applies (key : Setting) (w : Spec.Workspace) (width : Nat) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (tail : Code) (k : Action.Done Args) : Prop :=
  ∀ (env : Runtime) (vs : Args) (xs : Code), env.width = width → rest xs = tail →
    k env (env.state w pending) vs = response key w env pending loc lines xs vs

theorem parse (key : Setting) (has : (spaces raw).isEmpty = false) :
    ∃ k, perform .terminal (env.state w pending) loc env (Spec.Text.control key.name w raw)
            (resume loc lines tail) =
          perform .terminal (env.state w pending) loc env (Spec.Text.arguments w raw (key.name == "WIDTH")) k ∧
        Applies key w env.width pending loc lines tail k := by
  have other : (key.name == "KEY") = false := by cases key <;> rfl
  rw [Spec.Text.control,Action.bind,Action.environment]
  simp only [has,other,Bool.false_eq_true,ite_false,Action.bind]
  refine ⟨_,rfl,?_⟩
  intro e vs ys same last
  rw [← last,← same]
  cases key with
  | screen =>
    simp only [Setting.name,response,modeResult,field]
    by_cases h : vs[0]?.join = some 0
    · simp only [h,beq_self_eq_true,ite_true];rfl
    · simp only [beq_eq_false_iff_ne.mpr h,h,↓reduceIte];rfl
  | width =>
    simp only [Setting.name,response,widthResult,field]
    by_cases h : vs[0]?.join.getD 0 = 40 ∨ vs[0]?.join.getD 0 = 80
    · have eq : (vs[0]?.join.getD 0 == 40 || vs[0]?.join.getD 0 == 80) = true := by simp [h]
      simp only [eq,h,↓reduceIte];rfl
    · have eq : (vs[0]?.join.getD 0 == 40 || vs[0]?.join.getD 0 == 80) = false := by simpa using h
      simp only [eq,h,↓reduceIte];rfl
  | color =>
    simp only [Setting.name,response,field]
    cases vs[0]?.join
    case' none => simp only [colorResult]
    case' some fg =>
      by_cases good : fg < 32
      case' pos =>
        simp only [good,decide_true,Spec.Action.expect,ite_true,Action.bind,Action.pure,Action.write,colorResult]
        have text : toString "\x1b[" ++ toString (if fg ≥ 16 then 5 else 25) ++ toString ";" ++
            toString ((if fg % 16 < 8 then 30 else 90) + colorCode fg) ++ toString "m" =
            blink fg ++ paintText (colorBase fg) fg := by
          unfold blink paintText colorBase
          by_cases h : fg ≥ 16 <;> simp only [h,↓reduceIte,String.append_assoc] <;> rfl
        rw [text]
        apply congrArg (output _)
      case neg => simp only [good,decide_false,colorResult,ite_false];rfl
    all_goals
      cases hb : vs[1]?.join with
      | none => rfl
      | some bg =>
        by_cases good : bg < 8
        · simp only [good,decide_true,Spec.Action.expect,ite_true,Action.bind,Action.pure,Action.write,
            backgroundResult,paintText,String.append_assoc];rfl
        · simp only [good,decide_false,backgroundResult,Bool.false_eq_true,ite_false];rfl
  | locate =>
    simp only [Setting.name,response,locateResult,columnResult,rowResult,field,coordinate]
    rcases Bool.eq_false_or_eq_true (vs[2]?.join.all (· ≤ 1)) with vis|vis <;>
      rcases Bool.eq_false_or_eq_true (coordinate e.width vs[1]?.join) with col|col <;>
      rcases Bool.eq_false_or_eq_true (coordinate 25 vs[0]?.join) with row|row <;>
      unfold coordinate at col row <;>
      simp only [vis,row,col, Bool.and_true,Bool.and_false,Bool.false_eq_true,↓reduceIte] <;> try rfl
    cases vs[0]?.join <;> cases vs[1]?.join <;> cases vs[2]?.join <;>
      simp only [Spec.Action.expect,ite_true,Action.bind,Action.pure,Action.write] <;> rfl

end GWBasic.Proofs.Text.Terminal
