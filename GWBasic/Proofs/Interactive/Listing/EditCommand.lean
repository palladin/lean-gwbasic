import GWBasic.Proofs.Interactive.Listing.Edit

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

namespace Editing

verify_pc 5556 .. 5604
verify_pc 5672 .. 5696

theorem emptyCheck : Test.Chain .X1 5608 5584 (boundaryTests 11124) := by
  test_chain 5584 to 5608

theorem endCheck : Test.Chain .X1 5696 5672 (boundaryTests 5700) := by
  test_chain 5672 to 5696

theorem space : DropOne 5556 5584 := by drop_one 5556 to 5584

def response (s : Spec.State) (loc : Option Nat) (args : Code) :=
  if args = [] then Spec.report .terminal s loc .undefinedLine
  else match Spec.Parser.lineRef args with
  | none => Spec.report .terminal s loc .illegal
  | some (ref, tail) =>
    if tail = [] then Spec.editLine .terminal s loc ref else Spec.report .terminal s loc .syntaxError

theorem parser (start : Spec.Parser.skipSeparators p.body = .keyword .edit :: xs) :
    Spec.execute .terminal s p = response s p.line (splitArgs (spaces xs)).1 := by
  rw [Spec.execute, parse_command start (by decide), Spec.Parser.command, Spec.Parser.editCommand, response]
  generalize (splitArgs (spaces xs)).1 = ys
  by_cases empty : ys = []
  · subst ys; rfl
  rw [ite_eq_right empty, ite_eq_right (by simpa using empty)]
  cases Spec.Parser.lineRef ys with
  | none => rfl
  | some pair =>
    obtain ⟨ref, tail⟩ := pair
    cases tail <;> rfl

theorem executeEdit (render : Render) (correction : Correction) (h : Status s p stop m)
    (cur : Cursor stop xs m) (enough : 1246000 ≤ gas) :
    Sim (response s p.line (splitArgs xs).1) (exec gas 5584 m) := by
  obtain ⟨g, t, left, run, fr, next⟩ := cur.testEnd emptyCheck (by omega : 1245994+6 ≤ gas)
  have active := h.keep fr
  rw [run, response]
  split
  · exact report (d := .undefinedLine) active.active (.inl (by decide)) (by omega)
  obtain ⟨u, b, spare, status, _, invalid | ⟨ref, y, spec, small, val, after, call⟩⟩ :=
    editRef.run active next (by omega : 1160007+29847 ≤ g)
  · rw [invalid.1, invalid.2]
    exact report (d := .illegal) status.active (.inl (by decide)) (by omega)
  obtain ⟨v, c, lo, branch, kept, _⟩ := after.testEnd endCheck (by omega : 1160001+6 ≤ u)
  obtain ⟨k, rfl⟩ := splitGas v 1
  have act := status.keep kept
  rw [call, spec, branch]
  dsimp only
  split
  · let d := c.put .X7 (c.get .X17)
    have init : Frame c d [.X7] := Frame.refl.put (by decide)
    have value : d.get .X7 = .ofNat 64 (s.work.resolve ref) := by
      simp [d, get_put, kept.reg .X17 (by decide), val]
    rw [more (at5700 _)]
    exact editLine render (act.active.keep init) small value (by omega)
  · rw [more (at5696 _)]
    exact correction act (by omega)

end Editing

theorem editCommand (render : Render) (correction : Correction) : Handle (.keyword .edit) := by
  intro s p stop gas m xs h start _ cur enough
  obtain ⟨g, t, lo, run, active, next⟩ := argument Editing.space h cur enough
  change Sim _ (exec _ 5556 m)
  rw [Editing.parser start, run]
  exact Editing.executeEdit render correction active next (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow
