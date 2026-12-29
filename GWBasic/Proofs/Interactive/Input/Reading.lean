import GWBasic.Proofs.Interactive.Input.Magnitude
import GWBasic.Proofs.Interactive.Expression.Finish
import GWBasic.Proofs.Interactive.Expression.Read

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Value spaces)
open Packed

variable {m t : CPU.State} {gas stop budget : Nat} {xs ys : Code} {v : Value} {rs : List XReg}
  {sign : Bool}

abbrev Field := Option (Value × Code)

def separator (xs : Code) := xs = [] ∨ ∃ ys, xs = .char ',' :: ys

def Malformed (r : Field) := ∀ v rest, r = some (v,rest) → ¬separator rest

theorem noneBad : Malformed none := fun _ _ h => nomatch h

/-- A non-digit following a based literal may be rejected before
looking at the next target. It cannot end a field in either pass. -/
theorem invalid {r : Field} (h : Malformed r) {names : List Spec.Variable}
    (read : Spec.field xs = r) : Spec.fields names xs = none := by
  cases names with
  | nil => rfl
  | cons name names =>
    rw [Spec.fields,read]
    cases r with
    | none => rfl
    | some p =>
      obtain ⟨v,rest⟩ := p
      specialize h v rest rfl
      cases rest with
      | nil => exact False.elim (h (.inl rfl))
      | cons x ys =>
        have ne : x ≠ .char ',' := fun e => h (.inr ⟨ys, by rw [e]⟩)
        cases names <;> simp [ne,guard,bind,Option.bind] <;> split <;> simp_all

def cost (xs : Code) := 40 * size xs

theorem charge (ok : Store.CodeOK xs) :
    cost (spaces xs) + 5*leading (packed xs) ≤ cost xs := by
  have := leading_size ok
  unfold cost
  omega

/-- One successful field read leaves the separator in X1 and X4.
The parser's remaining input pays for all later fields. -/
inductive Reading (budget stop : Nat) (m : CPU.State) (r : Field)
    (run : Cycle Model.State) : Prop where
  | bad {g t} (lo : budget ≤ g) (step : run = exec g pc%L.redoInput t)
      (fr : Frame m t fieldRegs) (fail : Malformed r)
  | done {g t v ys} (lo : budget + cost ys ≤ g) (step : run = exec g pc%L.inputValue t)
      (fr : Frame m t fieldRegs) (ok : r = some (v,ys)) (cur : At stop ys t) (val : Holds t v)

theorem Reading.before {r : Field} {run run' : Cycle Model.State}
    (h : Reading budget stop t r run') (step : run = run') (fr : Frame m t rs)
    (ok : rs ⊆ fieldRegs := by decide) : Reading budget stop m r run := by
  cases h with
  | bad lo eq ft fail => exact .bad lo (step.trans eq) ((fr.weaken ok).trans ft) fail
  | done lo eq ft yes cur val => exact .done lo (step.trans eq) ((fr.weaken ok).trans ft) yes cur val

theorem numeric (h : At stop (.numeric v :: xs) m) (init : Expression.Init m)
    (pass : passId m) (neg : m.get .X5 = if sign then 1 else 0)
    (lo : budget + cost (.numeric v :: xs) + 450 ≤ gas) :
    Reading budget stop m (some (signed sign v,spaces xs))
      (exec gas (Expression.numericPC v.kind) m) := by
  have use := charge h.ok.tail
  have le : cost xs ≤ cost (.numeric v :: xs) :=
    Nat.mul_le_mul_left _ (size_le (List.suffix_cons _ _))
  obtain ⟨g,b,left,run,fr,cur,val⟩ := Expression.readNumber h init
    (by omega : budget+cost (spaces xs)+381+69+leading (packed xs)*5 ≤ gas)
  obtain ⟨i,t,low,finish,ft,held⟩ := endAtom (passKeep pass fr) val
    ((fr.reg _ (by decide)).trans neg) left
  exact .done low (run.trans finish)
    ((fr.weaken (by decide)).trans (ft.weaken (by decide))) rfl (cur.keep ft) held

theorem point (h : At stop (.char '.' :: xs) m) (init : Expression.Init m)
    (pass : passId m) (neg : m.get .X5 = if sign then 1 else 0)
    (lo : budget + cost (.char '.' :: xs) + 450 ≤ gas) :
    Reading budget stop m (some (signed sign (.single ⟨0⟩),spaces xs)) (exec gas pc%L.barePoint m) := by
  have use := charge h.ok.tail
  have le : cost xs ≤ cost (.char '.' :: xs) :=
    Nat.mul_le_mul_left _ (size_le (List.suffix_cons _ _))
  obtain ⟨g,b,left,run,fr,cur,val⟩ := Expression.readPoint h init
    (by omega : budget+cost (spaces xs)+381+9+leading (packed xs)*5 ≤ gas)
  obtain ⟨i,t,low,finish,ft,held⟩ := endAtom (passKeep pass fr) val
    ((fr.reg _ (by decide)).trans neg) left
  exact .done low (run.trans finish)
    ((fr.weaken (by decide)).trans (ft.weaken (by decide))) rfl (cur.keep ft) held

end GWBasic.Proofs.Interactive.Entry.Flow.Input
