import GWBasic.Proofs.Text.Print.Items

/-! Expose a single iteration of the PRINT USING loop in the independent specification. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core
open Spec (Code Datum Value)
open Spec.Text (Field)
open Spec.Session (perform lift)
variable {w : Spec.Workspace} {env : Spec.Environment} {loc : Option Nat}
  {cols i : Nat} {xs ys tail raw : Code} {steps : List Nat} {k : Action.Done Unit}
  {st : Spec.State} {fmt : Field} {v : Value} {x : Datum} {mask : String}


abbrev StatePair := Option Unit × Code
abbrev ItemStep := ForInStep StatePair

def separated (next : Code) : Spec.Action ItemStep :=
  let rest := Spec.spaces next
  if rest.isEmpty then pure (.done (some (),rest)) else pure (.yield (none,rest))

def ending (cols : Nat) (xs ys : Code) : Spec.Action ItemStep := do
  Spec.Text.endPrint cols
  return .done (some (← Spec.Action.expect ys.isEmpty),xs)

def suffix (cols : Nat) (xs ys : Code) : Spec.Action ItemStep :=
  match ys with
  | .char ';' :: more | .char ',' :: more => separated more
  | _ => ending cols xs ys

def each (w : Spec.Workspace) (cols : Nat) (fmt : Field) (_ : Nat) (pair : StatePair) :
    Spec.Action ItemStep := do
  let (x, after) ← Spec.Expression.read w pair.2
  let num := Spec.fixedField (← x.number) fmt.places fmt.width
  Spec.Text.row cols (fmt.before ++ num ++ fmt.after)
  suffix cols pair.2 after

def finishList (out : StatePair) : Spec.Action Unit := do
  match out.1 with
  | some u => return u
  | none => throw (.basic .syntaxError)

def values (w : Spec.Workspace) (cols : Nat) (fmt : Field) (steps : List Nat) (xs : Code) : Spec.Action Unit := do
  let out ← forIn steps (none,xs) (each w cols fmt)
  finishList out

def next (w : Spec.Workspace) (cols : Nat) (fmt : Field) (steps : List Nat) (loc : Option Nat)
    (k : Action.Done Unit) : Action.Done ItemStep :=
  fun e st v => match v with
    | .done out => perform .terminal st loc e (finishList out) k
    | .yield out => perform .terminal st loc e (do
        let result ← forIn steps out (each w cols fmt)
        finishList result) k

theorem step :
    perform .terminal st loc env (values w cols fmt (i::steps) xs) k =
      perform .terminal st loc env (each w cols fmt i (none,xs)) (next w cols fmt steps loc k) := by
  rw [values,List.forIn_cons,Action.bind,Action.bind]
  congr 1
  funext e s which
  cases which with
  | done => rfl
  | yield => rw [next];dsimp only;rw [Action.bind]

def number (cols : Nat) (fmt : Field) (loc : Option Nat) (k : Action.Done ItemStep)
    (xs ys : Code) : Action.Done Value :=
  fun e st n => perform .terminal st loc e
    (Spec.Text.row cols (fmt.before ++ Spec.fixedField n fmt.places fmt.width ++ fmt.after))
    (fun e' st' _ => perform .terminal st' loc e' (suffix cols xs ys) k)

def operand (cols : Nat) (fmt : Field) (loc : Option Nat) (k : Action.Done ItemStep)
    (xs : Code) : Expression.Success :=
  fun e st pair => perform .terminal st loc e pair.1.number (number cols fmt loc k xs pair.2)

theorem read {done : Action.Done ItemStep} :
    perform .terminal st loc env (each w cols fmt i (none,xs)) done =
      perform .terminal st loc env (Spec.Expression.read w xs) (operand cols fmt loc done xs) := by
  rw [each,Action.bind]
  congr 1
  funext e s pair
  rcases pair with ⟨x,ys⟩
  rw [Action.bind,operand]
  congr 1
  funext e' s' v
  rw [Action.bind]
  rfl


def repeatField (w : Spec.Workspace) (cols : Nat) (fmt : Field) (more : Code) :=
  values w cols fmt (List.range' 0 (more.length+1)) (Spec.spaces more)

def startList (w : Spec.Workspace) (cols : Nat) (mask : String) (tail : Code) : Spec.Action Unit := do
  Spec.Action.expect (!mask.isEmpty) .illegal
  let .char ';' :: more := tail | throw (.basic .syntaxError)
  let fmt ← Spec.Text.field mask
  repeatField w cols fmt more

def maskRead (w : Spec.Workspace) (cols : Nat) (loc : Option Nat) (k : Action.Done Unit) :
    Expression.Success :=
  fun e st pair => perform .terminal st loc e pair.1.string
    (fun e' st' mask => perform .terminal st' loc e' (startList w cols mask pair.2) k)

theorem setup :
    perform .terminal st loc env (Spec.Text.printUsing w cols raw) k =
      perform .terminal st loc env (Spec.Expression.read w raw) (maskRead w cols loc k) := by
  rw [Spec.Text.printUsing,Action.bind]
  congr 1
  funext e s pair
  rcases pair with ⟨x,ys⟩
  rw [Action.bind,maskRead]
  congr 1
  funext e' s' mask
  dsimp only [startList,repeatField,values]
  delta each
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,
    suffix,separated,ending,finishList]
  congr 6
  funext _
  split
  · congr 1
    funext fmt
    congr 2
    funext result
    rcases result with ⟨_|u,_⟩ <;> rfl
  · rename_i no
    split
    · exact (no _ rfl).elim
    · rfl

theorem endLine {e : Spec.Environment} :
    perform .terminal st loc e (ending cols xs ys) (next w cols fmt steps loc k) =
      perform .terminal st loc e (Spec.Text.endPrint cols)
        (fun e' st' _ => perform .terminal st' loc e' (Spec.Action.expect ys.isEmpty) k) := by
  rw [ending,Action.bind]
  congr 1
  funext e' st' _
  rw [Action.bind]
  rfl

end GWBasic.Proofs.Text.Print.Using
