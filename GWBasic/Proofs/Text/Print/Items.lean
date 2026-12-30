import GWBasic.Proofs.Text.Print.Row

/-! Expose a single iteration of the specification's PRINT list. The flag records whether a final separator should suppress the newline. -/

namespace GWBasic.Proofs.Text.Print

open Core
open Spec (Code Datum Token spaces)
open Spec.Session (perform lift)
open Expression (args rest)
variable {w : Spec.Workspace} {env : Runtime} {pending : Spec.Pending}
  {loc : Option Nat} {cols col i : Nat} {xs ys tail raw : Code} {trailing : Bool}
  {steps : List Nat} {k : Action.Done Unit} {st : Spec.State}


abbrev Fields := Option Unit × Code × Bool
abbrev Item := Spec.Action (ForInStep Fields)

def regular (w : Spec.Workspace) (cols : Nat) (xs : Code) : Item := do
  let (x,more) ← Spec.Expression.read w xs
  match x with
  | .str text =>
    Spec.Text.row cols text
    return .yield (none,more,false)
  | .num v =>
    if Device.terminal == Device.file && (← Spec.Action.column) == 0 && more.isEmpty && v.integerRow then
      Spec.Action.request (.notice .integer)
    Spec.Text.row cols v.text
    return .yield (none,more,false)

def content (w : Spec.Workspace) (cols : Nat) (xs : Code) : Item := do
  if let ("USING", tail) := Spec.identifier xs then
    return .done (some (← Spec.Text.printUsing w cols tail),xs,false)
  if let ("SPC", tail) := Spec.identifier xs then
    let .char '(' :: raw := spaces tail | throw (.basic .syntaxError)
    let (v,.char ')' :: more) ← Spec.Expression.read w raw | throw (.basic .syntaxError)
    Spec.Text.row cols (String.ofList (List.replicate (← v.natural 255) ' '))
    return .yield (none,spaces more,true)
  regular w cols xs

def item (w : Spec.Workspace) (cols : Nat) (_ : Nat) (state : Fields) : Item := do
  let xs := state.2.1
  match xs with
  | [] => return .done (none,xs,state.2.2)
  | .char c :: more =>
    if c == ';' || c == ',' then
      if c == ',' then
        let (text,col) := Spec.zone (← Spec.Action.column)
        Spec.Action.write text
        Spec.Action.setColumn col
      return .yield (none,spaces more,true)
  | _ => pure ()
  content w cols xs

def loop (w : Spec.Workspace) (cols : Nat) (steps : List Nat) (xs : Code) (trailing : Bool) : Spec.Action Unit := do
  let out ← forIn steps (none,xs,trailing) (item w cols)
  match out.1 with
  | some u => return u
  | none =>
    Spec.Action.expect out.2.1.isEmpty
    unless out.2.2 do Spec.Text.endPrint cols

theorem setup :
    perform .terminal st loc env (Spec.Text.print .terminal w xs) k =
      perform .terminal st loc env (loop w env.width (List.range' 0 xs.length) xs false) k := by
  rw [Spec.Text.print,Action.bind,Action.environment]
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have count : ([:xs.length] : Std.Legacy.Range).size = xs.length := by simp [Std.Legacy.Range.size]
  rw [count]
  dsimp only [loop]
  congr 3
  funext result
  rcases result with ⟨_|u,ys,tr⟩ <;> rfl

end GWBasic.Proofs.Text.Print
