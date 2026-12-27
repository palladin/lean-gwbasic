import Std.Data.TreeMap

/-! The first GW-BASIC subset has one statement per numbered line. -/

namespace GWBasic

abbrev LineNumber := Nat

/-- Variable indices 0 through 25 denote the ASCII letters A through Z. -/
abbrev Variable := Fin 26

def Variable.name (v : Variable) : String :=
  String.singleton (Char.ofNat ('A'.toNat + v.val))

inductive Expr where
  | literal (value : Int)
  | variable (name : Variable)
  deriving Repr, DecidableEq

inductive Statement where
  | assign (name : Variable) (expr : Expr)
  | print (expr : Expr)
  | goto (target : LineNumber)
  | endProgram
  deriving Repr, DecidableEq

/-- Strict line order also rules out duplicate line numbers. -/
structure Listing where
  lines : List (LineNumber × Statement)
  ordered : lines.Pairwise (fun a b => a.1 < b.1)
  deriving Repr, DecidableEq

namespace Listing

/-- Accept lines in any order. Reentering a line replaces its previous statement. -/
def ofList (lines : List (LineNumber × Statement)) : Listing :=
  let table := Std.TreeMap.ofList lines
  ⟨table.toList, (Std.TreeMap.ordered_keys_toList (t := table)).imp fun h =>
    Nat.compare_eq_lt.mp h⟩

/-- The entry point is the lowest numbered line, if any. -/
def first? (p : Listing) : Option LineNumber :=
  p.lines.head?.map Prod.fst

/-- A jump requires an exact target. A missing line remains observable as `none`. -/
def lookup? (p : Listing) (line : LineNumber) : Option Statement :=
  p.lines.lookup line

/-- Fall through to the next higher line number, skipping gaps. -/
def next? (p : Listing) (line : LineNumber) : Option LineNumber :=
  (p.lines.find? fun entry => line < entry.1).map Prod.fst

theorem lookup?_eq_some_iff {p : Listing} {line : LineNumber} {stmt : Statement} :
    p.lookup? line = some stmt ↔ (line, stmt) ∈ p.lines := by
  rw [lookup?, List.lookup_eq_some_iff, List.mem_iff_append]
  constructor
  · rintro ⟨before, after, split, _⟩
    exact ⟨before, after, split⟩
  · rintro ⟨before, after, split⟩
    refine ⟨before, after, split, ?_⟩
    intro entry h
    have order := p.ordered
    rw [split, List.pairwise_append] at order
    have lt : entry.1 < line := order.2.2 entry h (line, stmt) (by simp)
    exact bne_iff_ne.mpr (Nat.ne_of_gt lt)

private theorem ordered_numbers (p : Listing) :
    (p.lines.map Prod.fst).Pairwise (fun a b => min a b = a) :=
  List.pairwise_map.mpr (p.ordered.imp fun h => Nat.min_eq_left (Nat.le_of_lt h))

theorem first?_eq_min? (p : Listing) :
    p.first? = (p.lines.map Prod.fst).min? := by
  rw [first?, ← List.head?_map, List.min?_eq_head? p.ordered_numbers]

/-- Fall-through always selects the least line number strictly above the current one. -/
theorem next?_eq_min? (p : Listing) (line : LineNumber) :
    p.next? line = ((p.lines.map Prod.fst).filter fun n => line < n).min? := by
  rw [List.min?_eq_head? (p.ordered_numbers.filter _), List.head?_filter, List.find?_map]
  rfl

/-- The successor in storage order is exactly the BASIC fall-through line. -/
theorem next?_getElem? {p : Listing} {i : Nat} {pc : LineNumber} {stmt : Statement}
    (line : p.lines[i]? = some (pc, stmt)) :
    p.next? pc = p.lines[i + 1]?.map Prod.fst := by
  have order := p.ordered
  unfold next?
  generalize p.lines = xs at *
  induction xs generalizing i with
  | nil => simp at line
  | cons x xs ih =>
    obtain ⟨lt, rest⟩ := List.pairwise_cons.mp order
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at line
      subst x
      cases xs with
      | nil => simp
      | cons y ys =>
        have hy : pc < y.1 := lt y (by simp)
        simp [hy]
    | succ i =>
      rw [List.getElem?_cons_succ] at line
      have hx : x.1 < pc := lt _ (List.mem_of_getElem? line)
      rw [List.getElem?_cons_succ, ← ih line rest]
      simp [Nat.not_lt_of_ge (Nat.le_of_lt hx)]

end Listing

end GWBasic
