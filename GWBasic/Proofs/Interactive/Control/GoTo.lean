import GWBasic.Proofs.Interactive.Control.ReadReference
import GWBasic.Proofs.Interactive.Control.Standalone

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code spaces)
open Reader (digit)

verify_pc 4636 .. 4680

theorem gotoSpace : DropOne 4636 4664 := by drop_one 4636 to 4664

private def tests : List Test.Case := [⟨.lt, 48, 10872⟩, ⟨.ge, 58, 10872⟩]

private theorem gotoArgument : Test.Chain .X1 4680 4664 tests := by
  test_chain 4664 to 4680

private theorem targetPC : ∀ b : UInt8, Test.select 4680 (CPU.widen b) tests =
    if digit b then 4680 else 10872 := by decide +kernel

variable {s : Spec.State} {p : Spec.Cursor} {xs : Code} {stop gas reserve : Nat} {m : CPU.State}

theorem readCall (h : Status s p stop m) (cur : Cursor stop xs m)
    (d : digit (head xs)) (pc : Int64) (budget : reserve + 29839 ≤ gas) :
    ∃ g t y v, reserve ≤ g ∧ exec gas 8 (m.put .X30 pc.toUInt64.toBitVec) = exec g pc t ∧
      Status s p stop t ∧ Cursor stop y t ∧ v ≤ 65529 ∧ t.get .X17 = .ofNat 64 v ∧
      (∃ rest, Spec.lineNumber (splitArgs xs).1 = some (v, rest) ∧ spaces rest = (splitArgs y).1) ∧
      (splitArgs xs).2 = (splitArgs y).2 ∧
      (∀ q ∈ [XReg.X7, .X8], t.get q = m.get q) := by
  let a := m.put .X30 pc.toUInt64.toBitVec
  have fr : Frame m a [.X30] := Frame.refl.put (by decide)
  obtain ⟨g, t, y, v, lo, run, keep, after, small, val, num, rest⟩ := readReference (cur.keep fr) d budget
  rw [show CPU.returnPC a .X30 = pc by unfold CPU.returnPC a; rw [get_put, ite_eq_left rfl]] at run
  refine ⟨g, t, y, v, lo, run, (h.keep fr).keep keep, after, small, val, ?_, rest, ?_⟩
  · unfold reference at num
    cases eq : Spec.lineNumber (splitArgs xs).1 with
    | none => rw [eq] at num; contradiction
    | some pair =>
      obtain ⟨n, tail⟩ := pair
      rw [eq, Option.map_some] at num
      obtain ⟨e, tailEq⟩ := Prod.mk.inj (Option.some.inj num)
      exact ⟨tail, by rw [e], tailEq⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact (keep.reg _ (by decide)).trans (fr.reg _ (by decide))

theorem gotoCommand (correction : Correction) : Handle (.keyword .goTo) := by
  intro s p stop gas m xs h start _ cur enough
  obtain ⟨g, t, lo, run, active, next⟩ := argument gotoSpace h cur enough
  obtain ⟨k, rfl⟩ := splitGas g 4
  obtain ⟨u, a, left, check, saved, args⟩ := next.tests gotoArgument k
  rw [targetPC] at check
  have code : exec (k+4) 4664 t = _ := check
  change Sim _ (exec _ 4636 m)
  rw [run, code, Spec.execute, parse_command start (by decide), Spec.Parser.command]
  by_cases d : digit (head (spaces xs))
  · rw [ite_eq_left d]
    obtain ⟨v, rfl⟩ := splitGas u 1
    obtain ⟨g, b, y, n, spare, number, status, _, small, val, ⟨tail, spec, _⟩, _, _⟩ :=
      readCall (active.keep saved) args d 4684 (by omega : 677100 + 29839 ≤ v)
    rw [spec, more (at4680 _)]
    have enter : exec v 8 (a.put .X30 4684) = exec g 4684 b := number
    rw [enter]
    exact jump (p := {p with body := (splitArgs (spaces xs)).2}) status.active status.place small val spare
  · rw [ite_eq_right d, reference_none args.ok d]
    exact correction (active.keep saved) (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow
