import Std.Data.TreeMap

/-! The first GW-BASIC subset has one statement per numbered line. -/

namespace GWBasic

abbrev LineNumber := Nat

inductive Statement where
  | print (value : Int)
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

end Listing

end GWBasic
