import GWBasic.Proofs.Interactive.Print.Render
import GWBasic.Proofs.Interactive.Print.Zone

namespace GWBasic.Proofs.Interactive.Entry.Flow.Printing

open GWBasic.Core GWBasic.AArch64
open Spec (Code spaces)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop n : Nat} {xs : Code}

verify_pc L.separator .. L.nextItemSpace_20

private theorem nextItem : DropOne pc%L.separator pc%L.nextItem := by drop_one L.separator to L.nextItem

private theorem separator {c : Char} (ih : Loop n) (h : Status s p stop m)
    (cur : Cursor stop (.char c :: xs) m) (shape : Reach xs)
    (used : Expression.Consumed (.char c :: xs) xs)
    (length : (splitArgs (.char c :: xs)).1.length ≤ n+1)
    (lo : budget p (.char c :: xs) ≤ gas+108) :
    Sim (render s p (spaces xs) n true) (exec gas pc%L.separator m) := by
  have cost : budget p (spaces xs) + 4 + leading (packed xs)*6 + 1 ≤ gas := by
    have := leading_size cur.ok.tail
    have := size_le used.suffix
    have := used.spaces.weight
    unfold budget at *
    omega
  obtain ⟨j,rfl⟩ : ∃ j, gas = j+4+leading (packed xs)*6+1 :=
    ⟨gas-5-leading (packed xs)*6,by omega⟩
  obtain ⟨a,step,fr,after⟩ := nextItem.run cur rfl j
  rw [step]
  exact ih true (h.keep fr) after shape.spaces (spaces_twice _)
    (by have := used.spaces.shorter; omega) (by omega)

theorem semicolon (ih : Loop n) (suppress : Bool) (h : Status s p stop m)
    (cur : Cursor stop (.char ';' :: xs) m) (shape : Reach (.char ';' :: xs))
    (length : (splitArgs (.char ';' :: xs)).1.length ≤ n+1)
    (lo : budget p (.char ';' :: xs) ≤ gas+13) :
    Sim (render s p (.char ';' :: xs) (n+1) suppress) (exec gas pc%L.separator m) := by
  have eq : render s p (.char ';' :: xs) (n+1) suppress = render s p (spaces xs) n true := by
    unfold render
    rw [split_cons _ (by decide) (by decide) (by decide),split_spaces]
    rfl
  rw [eq]
  exact separator ih h cur shape.tail (.one _ _) length (by omega)

theorem comma (ih : Loop n) (suppress : Bool) (h : Status s p stop m)
    (cur : Cursor stop (.char ',' :: xs) m) (shape : Reach (.char ',' :: xs))
    (length : (splitArgs (.char ',' :: xs)).1.length ≤ n+1)
    (lo : budget p (.char ',' :: xs) ≤ gas+13) :
    Sim (render s p (.char ',' :: xs) (n+1) suppress) (exec gas pc%L.comma m) := by
  have eq : render s p (.char ',' :: xs) (n+1) suppress = Spec.emit (Spec.zone s.column).1
      (render {s with column := (Spec.zone s.column).2} p (spaces xs) n true) := by
    unfold render
    rw [split_cons _ (by decide) (by decide) (by decide),split_spaces]
    rfl
  have base : 95 ≤ gas := by unfold budget at lo; omega
  obtain ⟨j, rfl⟩ := splitGas gas 95
  obtain ⟨g,t,left,run,fr,col,bound⟩ := zone h.active.width h.active.column j
  rw [eq,run]
  exact Match.output _ (separator ih (h.col fr bound col) (cur.keep fr)
    shape.tail (.one _ _) length (by omega))

end GWBasic.Proofs.Interactive.Entry.Flow.Printing
