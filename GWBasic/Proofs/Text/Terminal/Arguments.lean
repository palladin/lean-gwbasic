import GWBasic.Proofs.Text.Terminal.Locate
import GWBasic.Proofs.Text.Terminal.Mode
import GWBasic.Proofs.Text.Terminal.Color
import GWBasic.Proofs.Text.Action

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Interactive.Entry (splitGas)
open Kraken.AArch64 (MachineData MachineState)
open Spec (Code spaces Datum)
open Statement (Fragment delimiter)
open Interactive.Entry.Flow (head)
open Expression (args rest)
open Spec.Session (perform lift)
open Control.Path (more)
open Evaluation (Focus resume)
open Spec.Text (colorCode)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {loc : Option Nat} {lines : List Spec.Line} {gas n i j a last : Nat}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending} {vs : Args} {key : Setting}
  {v : Datum} {raw tail : Code} {k : Action.Done Args} {steps : List Nat}

/-! The argument reader can allocate variables. The continuation sees the original page width and the current bindings and column. -/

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

/-! Expose one iteration of the bounded argument reader. The specification builds a reversed list, while the assembly fills the slots from left to right. -/

abbrev Fields := Args × Code

def punctuation (width : Bool) (out : Args) (xs : Code) : Spec.Action (ForInStep Fields) := do
  if xs.isEmpty then return .done (out,xs)
  let .char ',' :: more := xs | do
    throw (.basic (if width && out.length == 1 then .illegal else .syntaxError))
    return .yield (out,xs)
  return .yield (out, spaces more)

def item (w : Spec.Workspace) (width : Bool) (_ : Nat) (st : Fields) :
    Spec.Action (ForInStep Fields) := do
  let out := st.1
  let xs := st.2
  Spec.Action.expect (out.length < 3)
  Spec.Action.expect (!xs.isEmpty) .missing
  if xs.head? == some (.char ',') then
    punctuation width (none :: out) xs
  else
    let (v, tail) ← Spec.Expression.read w xs
    punctuation width (some (← v.natural 255) :: out) tail

def loop (w : Spec.Workspace) (key : Setting) (steps : List Nat) (vs : Args) (xs : Code) :
    Spec.Action Args := do
  let st ← forIn steps (vs.reverse,xs) (item w (key.name == "WIDTH"))
  Spec.Action.expect st.2.isEmpty
  return st.1.reverse

theorem setup (trim : spaces raw = xs) :
    Spec.Text.arguments w raw (key.name == "WIDTH") =
      loop w key (List.range' 0 4) [] xs := by
  rw [Spec.Text.arguments,trim]
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

def run (key : Setting) (w : Spec.Workspace) (pending : Spec.Pending) (loc : Option Nat)
    (k : Action.Done Args) (steps : List Nat) (vs : Args) (env : Runtime) (xs : Code) :=
  perform .terminal (env.state w pending) loc env (loop w key steps vs (args xs)) k

def invalid (key : Setting) (vs : Args) : Spec.Diagnostic :=
  if key.name == "WIDTH" && vs.length == 1 then .illegal else .syntaxError

def after (key : Setting) (w : Spec.Workspace) (loc : Option Nat)
    (k : Action.Done Args) (steps : List Nat) (vs : Args) (env : Spec.Environment)
    (st : Spec.State) (xs : Code) :=
  match xs with
  | [] => k env st vs
  | .char ',' :: more => perform .terminal st loc env (loop w key steps vs (spaces more)) k
  | _ => lift env (Spec.report .terminal st loc (invalid key vs))

def convert (key : Setting) (w : Spec.Workspace) (loc : Option Nat)
    (k : Action.Done Args) (steps : List Nat) (vs : Args) : Action.Done (Datum × Code) :=
  fun env st pair => perform .terminal st loc env (pair.1.natural 255)
    (fun e s i => after key w loc k steps (vs ++ [some i]) e s pair.2)

theorem one (fit : vs.length < 3) (present : (args xs).isEmpty = false) :
    run key w pending loc k (i::steps) vs env xs =
      if (args xs).head? == some (.char ',') then
        after key w loc k steps (vs++[none]) env (env.state w pending) (args xs)
      else perform .terminal (env.state w pending) loc env (Spec.Expression.read w (args xs))
        (convert key w loc k steps vs) := by
  rw [run,loop,List.forIn_cons]
  simp only [item,List.length_reverse,fit,present,decide_true,Bool.not_false,
    Spec.Action.expect,ite_true,Action.bind,Action.pure]
  split
  · rename_i comma
    simp only [punctuation,present,Bool.false_eq_true,ite_false]
    have eq := beq_iff_eq.mp comma
    obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp eq
    rw [eq]
    simp only [after,loop,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      Action.pure,Action.bind]
    rfl
  · rw [Action.bind]
    congr 1
    funext e s pair
    obtain ⟨v,ys⟩ := pair
    simp only [convert,Action.bind]
    congr 1
    funext d u a
    cases ys with
    | nil =>
      simp only [punctuation,List.isEmpty_nil,ite_true,Action.pure,
        List.reverse_cons,List.reverse_reverse,after]
    | cons t ts =>
      simp only [punctuation,List.isEmpty_cons,Bool.false_eq_true,ite_false]
      split
      · rename_i h
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        simp only [after,loop,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
          Action.pure,Action.bind]
        rfl
      · rename_i h
        rw [after]
        · simp only [invalid,List.length_cons,List.length_append,List.length_reverse,List.length_nil,
            Nat.zero_add];rfl
        · exact nofun
        · exact h

theorem full (limit : 3 ≤ vs.length) :
    run key w pending loc k (i::steps) vs env xs = failure w env pending loc .syntaxError := by
  rw [run,loop,List.forIn_cons]
  simp only [item,List.length_reverse,Nat.not_lt.mpr limit,decide_false];rfl

theorem missing (fit : vs.length < 3) (empty : args xs = []) :
    run key w pending loc k (i::steps) vs env xs = failure w env pending loc .missing := by
  rw [run,loop,List.forIn_cons,empty]
  simp only [item,List.length_reverse,fit,decide_true];rfl

end GWBasic.Proofs.Text.Terminal
