import GWBasic.Proofs.Interactive.Control.Select
import GWBasic.Proofs.Interactive.Control.Jump

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token)
open Spec.Parser (skipSeparators)

variable {s : Spec.State} {p : Spec.Cursor} {stop gas : Nat} {m t : CPU.State}
  {x : Token} {xs : Code}

theorem Status.tokens (h : Status s p stop m) (start : skipSeparators p.body = x :: xs) :
    Reach (x :: xs) := by
  rw [← start]
  exact h.source.separators

theorem Status.skip (h : Status s p stop m) (cur : Cursor stop xs m)
    (parsed : Spec.parseStatement p.body = .ok (.skip, [])) (enough : 40000 ≤ gas) :
    Sim (Spec.execute .terminal s p) (exec gas pc%L.endLine m) := by
  rw [Spec.execute, parsed]
  exact endLine h.active h.place cur.toBuffer cur.ptr enough

/-- What the handler for the first non-separator token must prove. -/
def Handle (x : Token) : Prop :=
  ∀ {s p stop gas m xs}, Status s p stop m →
    skipSeparators p.body = x :: xs → x ≠ .char '\'' →
    Cursor stop (x :: xs) m → 2260000 + extra p ≤ gas →
    Sim (Spec.execute .terminal s p) (exec gas (tokenPC x) m)

theorem dispatch (handlers : ∀ x, Handle x) : Dispatch := by
  intro s p stop gas m h enough
  have bound := h.cursor.bound
  have cap : 2260037+6+11*2295 ≤ Scan.remaining := by decide
  obtain ⟨g, t, lo, run, fr, cur⟩ := separators true h.cursor (space_free _)
    (by omega : 2260037+extra p+6+11*size (Spec.spaces p.body) ≤ gas)
  rw [space_skip] at run cur
  have active := h.toStatus.keep fr
  change Sim _ (exec _ (top true) _)
  rw [run, donePC]
  by_cases done : head (skipSeparators p.body) = 0 ∨ head (skipSeparators p.body) = 39
  · rw [ite_eq_left (by simpa using done)]
    apply active.skip cur _ (by omega)
    rw [Spec.parseStatement]
    rcases done with zero | comment
    · rw [(head_zero cur.ok).mp zero]; rfl
    · obtain ⟨xs, eq⟩ := (head_quote cur.ok).mp comment
      rw [eq]; rfl
  · rw [ite_eq_right (by simpa using done), ite_eq_left rfl]
    cases eq : skipSeparators p.body with
    | nil => exact False.elim (done (.inl (by rw [eq]; rfl)))
    | cons x xs =>
      have notComment : x ≠ .char '\'' := by
        intro e
        exact done (.inr (by rw [eq, e]; rfl))
      rw [eq] at cur
      obtain ⟨u, rfl⟩ := splitGas g 37
      obtain ⟨k, a, remaining, step, keep, next⟩ := select cur u
      rw [step]
      exact handlers x (active.keep keep) eq notComment next (by omega)

theorem rem : Handle (.keyword .rem) := by
  intro s p stop gas m xs h start _ cur enough
  exact h.skip cur (by rw [Spec.parseStatement, start]; rfl) (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow
