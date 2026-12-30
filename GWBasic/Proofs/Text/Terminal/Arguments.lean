import GWBasic.Proofs.Text.Terminal.Effects

/-! Expose one iteration of the bounded argument reader. The specification builds a reversed list, while the assembly fills the slots from left to right. -/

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
