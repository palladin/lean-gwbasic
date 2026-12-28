import Reference.Language.Syntax

namespace GWBasic.Reference

/-- A fresh RUN initializes every letter to zero. -/
abbrev Environment := Variable → Int

instance : Repr Environment where
  reprPrec env := reprPrec (List.ofFn env)

instance : DecidableEq Environment := fun a b =>
  decidable_of_iff (∀ v, a v = b v) ⟨fun h => funext h, fun h v => congrFun h v⟩

def Environment.empty : Environment := fun _ => 0

def Environment.set (env : Environment) (dest : Variable) (value : Int) : Environment :=
  fun name => if name = dest then value else env name

def Expr.eval (env : Environment) : Expr → Int
  | .literal value => value
  | .variable name => env name

/-- The program counter is a zero-based statement index in the listing. -/
structure BasicState where
  program : Listing
  index : Nat
  env : Environment := Environment.empty
  deriving Repr, DecidableEq

def BasicState.initial? (program : Listing) : Option BasicState :=
  program.first?.map fun _ => { program, index := 0 }

/-- A BASIC outcome is independent of the fuel supplied by the observer. -/
inductive Outcome where
  | halted
  | undefinedLine (target source : LineNumber)
  | statementError (error : StatementError) (line : LineNumber)
  deriving Repr, DecidableEq

end GWBasic.Reference
