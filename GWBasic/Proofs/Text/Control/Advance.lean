import GWBasic.Proofs.Text.Control.EndLine
import GWBasic.Proofs.Text.Statement.Advance

/-! Advance a stored statement on the same line or pass the final
NUL and start the next record. Both transitions can request a break. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry (Frame located afterSpaces)
open Statement (Cursor Fragment Rest)
open Spec (Code)
open Kraken.AArch64 (MachineState)

variable {w shadow : Spec.Workspace} {env : Runtime} {pre post : List Row}
  {row : Fragment} {gas : Nat} {s : CPU.State} {m : MachineState} {P : Invariant} {xs src : Code}

def advancing (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (n : Nat) (post : List Row) (src : Code) :=
  Spec.Session.lift env (Spec.advance .terminal (env.state w pending) ⟨some n,src,post.map Row.source⟩)

theorem advance (live : Live w env shadow (Statement.After.done (row.bytes.headD 0)) s m)
    (position : Position w shadow pre (row.origin::post)) (base : s.get .X10 = .ofNat 64 (address pre))
    (mode : s.get .X24 = 1) (number : s.get .X12 = .ofNat 64 row.origin.number)
    (column : s.get .X13 = .ofNat 64 env.column) (frames : Frames.Represents w shadow env.stack s) (ok : CodeOK row.encoded.body)
    (cur : Cursor (stop pre row.origin) row.bytes s) (first : row.bytes.headD 0 ≠ 32)
    (pending : Spec.Pending) (budget : 740000 ≤ gas) :
    Matches (Related P) (advancing w env pending row.origin.number post row.source.body)
      (Console.cycle .terminal gas (.running none m)) := by
  have done := row.empty ok
  unfold Statement.After.done at live
  unfold advancing Spec.advance
  dsimp only
  split
  · rename_i yes
    rw [ite_eq_left (done.mp yes)] at live
    have size : (row.encoded.body.flatMap tokenBytes).length ≤ stop pre row.origin := cur.size
    have bound := cur.fits
    exact end_line live position mode column frames ok cur pending (by omega)
  · rename_i no
    rw [ite_eq_right (mt done.mpr no)] at live
    have same : afterSpaces row.bytes = row.bytes := by
      cases eq : row.bytes with
      | nil => rfl
      | cons b bs => rw [eq,List.headD_cons] at first; simp [afterSpaces,first]
    have place : AtStatement w env shadow pre row post textpc%L.nextStatement s m :=
      ⟨live,position,base,number,mode,by rw [same];exact cur⟩
    obtain ⟨u,path,cont,stop⟩ := place.poll (env:=env) column frames (gas := gas) (by omega)
    rw [path]
    apply Matches.request
    intro answer
    cases answer
    · exact .next (.program cont)
    · exact .next (.program stop)

theorem afterStatement (h : Rest row xs src) (ok : CodeOK row.encoded.body)
    (live : Live w env shadow textpc%L.afterStatement s m)
    (position : Position w shadow pre (row.origin::post)) (base : s.get .X10 = .ofNat 64 (address pre))
    (mode : s.get .X24 = 1) (number : s.get .X12 = .ofNat 64 row.origin.number)
    (column : s.get .X13 = .ofNat 64 env.column) (frames : Frames.Represents w shadow env.stack s)
    (cur : Cursor (stop pre row.origin) (xs.flatMap tokenBytes) s)
    (pending : Spec.Pending) (enough : 740000 + 10 * (xs.flatMap tokenBytes).length + 6 ≤ gas) :
    Matches (Related P) (advancing w env pending row.origin.number post src)
      (Console.cycle .terminal gas (.running none m)) := by
  have boundary : (xs.flatMap tokenBytes).headD 0 = 0 ∨ (xs.flatMap tokenBytes).headD 0 = 39 ∨
      (xs.flatMap tokenBytes).headD 0 = 58 := by
    rcases h.boundary with rfl | ⟨ys,rfl⟩ | ⟨ys,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  obtain ⟨g,t,u,ge,fr,cursor,actual,upper,path⟩ := Statement.After.run cur live.here.rep boundary enough
  have raw : Statement.skip (xs.flatMap tokenBytes) = h.fragment.bytes := Statement.skip_raw (ok.sub h.suffix.subset)
  have first := Statement.free (xs.flatMap tokenBytes)
  rw [raw] at cursor actual first
  rw [path]
  exact advance (row := h.fragment) (live.move fr actual upper) position ((fr.reg _ (by decide)).trans base)
    ((fr.reg _ (by decide)).trans mode) ((fr.reg _ (by decide)).trans number)
    ((fr.reg _ (by decide)).trans column) (frames.same fr.mem) ((ok.sub h.suffix.subset).sub (List.dropWhile_subset _))
    cursor first pending ge

end GWBasic.Proofs.Text.Control
