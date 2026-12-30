import GWBasic.Proofs.Text.Statement.After
import GWBasic.Proofs.Text.Statement.EndLine
import GWBasic.Proofs.Text.Relation

/-! Synchronize a direct continuation at the prompt or at the next
break request. The suffix is recovered from the original packed line. -/

namespace GWBasic.Proofs.Text.Statement

open Core AArch64 Interactive
open Interactive.Entry (Frame Context located)
open Interactive.Entry.Store.Extended (CodeOK tag_ok)
open Record (unpack)
open Spec (Code Token)
open Spec.Parser (skipSeparators)
open Kraken.AArch64 (MachineState)

variable {w : Spec.Workspace} {env : Runtime} {packed : Spec.Workspace}
variable {s : CPU.State} {m : MachineState} {row : Fragment} {gas : Nat} {P : Invariant}

def advance (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending) (src : Code) :=
  Spec.Session.lift env (Spec.advance .terminal (env.state w pending) ⟨none,src,[]⟩)

theorem Fragment.empty (row : Fragment) (ok : CodeOK row.encoded.body) :
    row.source.body.isEmpty = true ↔ row.bytes.headD 0 = 0 := by
  rw [← row.inverse, Fragment.bytes]
  cases eq : row.encoded.body with
  | nil => exact iff_of_true rfl rfl
  | cons t xs =>
    rw [eq] at ok
    obtain ⟨a,as,h,_⟩ := expanded_head ok
    rw [first_token]
    change (Record.unpackToken t ++ unpack xs).isEmpty = true ↔ _
    rw [h,List.cons_append]
    exact iff_of_false (by simp) (tag_ok ok).1

theorem Place.advance (p : Place w env packed row (After.done (row.bytes.headD 0)) s m)
    (pending : Spec.Pending) (enough : 40 ≤ gas) :
    Matches (Related P) (advance w env pending row.source.body)
      (Console.cycle .terminal gas (.running none m)) := by
  have empty := row.empty p.ok
  unfold After.done at p
  unfold Statement.advance Spec.advance
  dsimp only
  split
  · rename_i yes
    rw [ite_eq_left (empty.mp yes)] at p
    exact (end_line p.saved p.work p.here enough).matches
  · rename_i no
    rw [ite_eq_right (mt empty.mpr no)] at p
    obtain ⟨u,path,cont,stop⟩ := p.poll (gas := gas) (by omega)
    rw [path]
    apply Matches.request
    intro answer
    cases answer
    · exact .next (.paused cont)
    · exact .next (.paused stop)

theorem free (bs : List UInt8) : (skip bs).headD 0 ≠ 32 := by
  have first := List.head?_dropWhile_not (fun b : UInt8 => b == 32 || b == 58) bs
  unfold skip
  cases eq : bs.dropWhile (fun b => b == 32 || b == 58) with
  | nil => decide
  | cons b tail =>
    rw [eq] at first
    exact (show b ≠ 32 ∧ b ≠ 58 by simpa using first).1

variable {xs src : Code}

theorem Rest.run (h : Rest row xs src) (ok : CodeOK row.encoded.body)
    (pending : Spec.Pending) (saved : Saved w env packed s m) (work : Work w env packed s)
    (buf : bytesAt s 61440 (code row.origin ++ [0]))
    (here : Reader.Result s m textpc%L.afterStatement s m)
    (cur : Cursor row.stop (xs.flatMap tokenBytes) s)
    (enough : 40 + 10 * (xs.flatMap tokenBytes).length + 6 ≤ gas) :
    Matches (Related P) (advance w env pending src) (Console.cycle .terminal gas (.running none m)) := by
  have boundary : (xs.flatMap tokenBytes).headD 0 = 0 ∨ (xs.flatMap tokenBytes).headD 0 = 39 ∨
      (xs.flatMap tokenBytes).headD 0 = 58 := by
    rcases h.boundary with rfl | ⟨ys,rfl⟩ | ⟨ys,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  obtain ⟨g,t,u,ge,fr,cursor,actual,upper,path⟩ := After.run cur here.rep boundary enough
  have raw : skip (xs.flatMap tokenBytes) = h.fragment.bytes := skip_raw (ok.sub h.suffix.subset)
  have first := free (xs.flatMap tokenBytes)
  rw [raw] at cursor actual first
  have reached := here.advance actual upper (fun _ _ _ _ => by rw [CPU.State.read,fr.mem];rfl)
  have place : Place w env packed h.fragment (After.done (h.fragment.bytes.headD 0)) t u :=
    ⟨saved.unchanged reached.memory,work.move fr,
     ⟨actual,reached.base,reached.stack,reached.slot,⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩,
     buf.same fr.mem,(ok.sub h.suffix.subset).sub (List.dropWhile_subset _),cursor,first⟩
  rw [path]
  exact place.advance pending ge

end GWBasic.Proofs.Text.Statement
