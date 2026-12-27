import GWBasic.Language.Syntax

namespace GWBasic

/-- The program counter names the BASIC line about to execute. -/
structure BasicState where
  program : Listing
  pc : LineNumber
  deriving Repr, DecidableEq

def BasicState.initial? (program : Listing) : Option BasicState :=
  program.first?.map fun pc => { program, pc }

/-- A BASIC outcome is independent of the fuel supplied by the observer. -/
inductive Outcome where
  | halted
  | undefinedLine (target : LineNumber)
  deriving Repr, DecidableEq

end GWBasic
