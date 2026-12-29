import GWBasic.Proofs.Interactive.Loop.Sites
import GWBasic.Proofs.Interactive.Loop.Clauses
import GWBasic.Proofs.Interactive.Expression.Atom
import GWBasic.Proofs.Interactive.Assignment.Memory

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value spaces NumericType)
open Packed Arithmetic
open Expression (cost Protected)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop budget : Nat} {xs : Code}
  {v : Value} {j : Fin 26} {kind : NumericType}

theorem converted {pc dst} (site : Conversion.Site pc dst)
    (h : Status s p stop m) (cur : Cursor stop xs m)
    (pos : m.get .X2 = .ofNat 64 (slot j kind)) (val : Holds m v)
    (code : m.get .X8 = width kind)
    (lo : budget+403 ≤ gas) (base : Expression.reserve p ≤ budget)
    (next : Spec.State → Value → Spec.Response)
    (cont : ∀ {g col t z}, Status {s with column := col} p stop t → Cursor stop xs t →
      Frame m t Conversion.deliveryRegs → Holds t z → z.kind = kind →
      t.get .X2 = .ofNat 64 (slot j kind) → budget ≤ g → Sim (next {s with column := col} z) (exec g dst t)) :
    Sim (Spec.evaluate .terminal s p.line (v.coerceTo kind) next) (exec gas pc m) := by
  obtain ⟨l,rfl⟩ := splitGas gas 403
  obtain ⟨g,t,left,res⟩ := site.run val code l
  generalize eq : v.coerceTo kind = e at res ⊢
  cases res with
  | ok fr held step =>
    rw [step]
    exact cont (col := s.column) (h.keep fr) (cur.keep fr) (fr.weaken (by decide)) held
      (coerced_kind (by rw [eq]; rfl : outcome (v.coerceTo kind) = some _))
      ((fr.reg _ (by decide)).trans pos) (by omega)
  | error fr step =>
    rw [step]
    exact Expression.diagnostic .overflow (h.keep fr) (by omega)
  | warning fr zero held step =>
    rw [step]
    exact Match.output "Overflow\r\n".toUTF8.data.toList <|
      cont (col := 0) (h.col fr (by decide) zero) (cur.keep fr) fr held
        (coerced_kind (by rw [eq]; rfl : outcome (v.coerceTo kind) = some _))
        ((fr.reg _ (by decide)).trans pos) (by omega)

theorem operand (ops : Expression.Operators) (h : Status s p stop m)
    (cur : Cursor stop xs m) (src : Reach xs) (free : spaces xs = xs)
    (pos : m.get .X2 = .ofNat 64 (slot j kind))
    (pc : Int64) (base : Expression.reserve p+240 ≤ budget)
    (lo : budget + cost xs + 6 ≤ gas) (next : Spec.State → Value × Code → Spec.Response)
    (cont : ∀ {g col t z ys}, Expression.Consumed xs ys → Status {s with column := col} p stop t →
      Cursor stop ys t → Reach ys → spaces ys = ys → Holds t z →
      t.get .X2 = .ofNat 64 (slot j kind) → Protected m t → budget+cost ys+246 ≤ g →
      Sim (next {s with column := col} (z,(splitArgs ys).1)) (exec g pc t)) :
    Sim (Spec.evaluate .terminal s p.line (Expression.full s.work.vars (splitArgs xs).1) next)
      (exec gas pc%L.atom (m.put .X30 pc.toUInt64.toBitVec)) := by
  rw [Expression.evaluate_eq_present (p := p)]
  apply Expression.atomKeeping ops h cur src free pc base lo
  intro col g ys v t used status next source clean held dest safe fuel
  exact cont used status next source clean held (dest.trans pos) safe fuel

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
