import Std.Data.TreeMap

/-! Numbered BASIC lines in statement order. -/

namespace GWBasic.Reference

abbrev LineNumber := Nat

/-- Variable indices 0 through 25 denote the ASCII letters A through Z. -/
abbrev Variable := Fin 26

def Variable.name (v : Variable) : String :=
  String.singleton (Char.ofNat ('A'.toNat + v.val))

inductive Expr where
  | literal (value : Int)
  | variable (name : Variable)
  deriving Repr, DecidableEq

/-- Errors that can be detected while reading a statement but are raised
only if control reaches it. The numbers are GW-BASIC's ERR codes. -/
inductive StatementError where
  | syntaxError
  | missingOperand
  deriving Repr, DecidableEq

def StatementError.code : StatementError → Nat
  | .syntaxError => 2
  | .missingOperand => 22

def StatementError.ofCode? : Nat → Option StatementError
  | 2 => some .syntaxError
  | 22 => some .missingOperand
  | _ => none

instance : ToString StatementError where
  toString
    | .syntaxError => "Syntax error"
    | .missingOperand => "Missing operand"

inductive Statement where
  | assign (name : Variable) (expr : Expr)
  | print (expr : Expr)
  | goto (target : LineNumber)
  | endProgram
  | skip
  | invalid (error : StatementError)
  deriving Repr, DecidableEq

/-- Equal line numbers are consecutive statements of one compound line.
The index distinguishes positions within the line, including after a jump. -/
structure Listing where
  statements : List (LineNumber × Statement)
  ordered : statements.Pairwise (fun a b => a.1 ≤ b.1)
  deriving Repr, DecidableEq

namespace Listing

/-- Replace a whole line on each edit, then preserve its statement order. -/
def ofLines (lines : List (LineNumber × List Statement)) : Listing :=
  let table := Std.TreeMap.ofList lines
  ⟨table.toList.flatMap (fun (n, body) => body.map (n, ·)), by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      exact List.pairwise_map.mpr (List.pairwise_of_forall (fun _ _ => Nat.le_refl _))
    · apply (Std.TreeMap.ordered_keys_toList (t := table)).imp
      intro a b h x hx y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact Nat.le_of_lt (Nat.compare_eq_lt.mp h)⟩

/-- Convenient constructor for programs with a single statement per line. -/
def ofList (lines : List (LineNumber × Statement)) : Listing :=
  ofLines (lines.map fun (n, stmt) => (n, [stmt]))

def first? (p : Listing) : Option LineNumber :=
  p.statements.head?.map Prod.fst

/-- A GOTO enters the first statement of the target line. -/
def findLine? (p : Listing) (target : LineNumber) : Option Nat :=
  p.statements.findIdx? (fun entry => target == entry.1)

theorem findLine?_eq_some_iff {p : Listing} {target : LineNumber} {i : Nat} :
    p.findLine? target = some i ↔
      ∃ h : i < p.statements.length, target = p.statements[i].1 ∧
        ∀ j, (_ : j < i) → target ≠ p.statements[j].1 := by
  simp only [findLine?, List.findIdx?_eq_some_iff_getElem, beq_iff_eq, ne_eq]

/-- Inspect the first statement on a numbered line. -/
def lookup? (p : Listing) (line : LineNumber) : Option Statement :=
  p.statements.lookup line

/-- Next distinct line for listing navigation. Execution advances one statement. -/
def next? (p : Listing) (line : LineNumber) : Option LineNumber :=
  (p.statements.find? fun entry => line < entry.1).map Prod.fst

private theorem ordered_numbers (p : Listing) :
    (p.statements.map Prod.fst).Pairwise (fun a b => min a b = a) :=
  List.pairwise_map.mpr (p.ordered.imp fun h => Nat.min_eq_left h)

theorem first?_eq_min? (p : Listing) :
    p.first? = (p.statements.map Prod.fst).min? := by
  rw [first?, ← List.head?_map, List.min?_eq_head? p.ordered_numbers]

theorem next?_eq_min? (p : Listing) (line : LineNumber) :
    p.next? line = ((p.statements.map Prod.fst).filter fun n => line < n).min? := by
  rw [List.min?_eq_head? (p.ordered_numbers.filter _), List.head?_filter, List.find?_map]
  rfl

end Listing

end GWBasic.Reference
