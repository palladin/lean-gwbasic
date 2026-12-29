import GWBasic.Proofs.Interactive.Control.ReadReference
import GWBasic.Proofs.Interactive.Control.Standalone

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code spaces)
open Reader (digit)

verify_pc L.goto .. L.gotoArgument_16

theorem gotoSpace : DropOne pc%L.goto pc%L.gotoArgument := by drop_one L.goto to L.gotoArgument

private def tests : List Test.Case := [⟨.lt, 48, pc%L.syntax⟩, ⟨.ge, 58, pc%L.syntax⟩]

private theorem gotoArgument : Test.Chain .X1 pc%L.gotoArgument_16 pc%L.gotoArgument tests := by
  test_chain L.gotoArgument to L.gotoArgument_16

private theorem targetPC : ∀ b : UInt8, Test.select pc%L.gotoArgument_16 (CPU.widen b) tests =
    if digit b then pc%L.gotoArgument_16 else pc%L.syntax := by decide +kernel

variable {s : Spec.State} {p : Spec.Cursor} {xs : Code} {stop gas reserve : Nat} {m : CPU.State}

theorem readCall (h : Status s p stop m) (cur : Cursor stop xs m)
    (d : digit (head xs)) (pc : Int64) (budget : reserve + 29839 ≤ gas) :
    ∃ g t y v, reserve ≤ g ∧ exec gas pc%L.readLineNumber (m.put .X30 pc.toUInt64.toBitVec) = exec g pc t ∧
      Status s p stop t ∧ Cursor stop y t ∧ v ≤ 65529 ∧ t.get .X17 = .ofNat 64 v ∧
      (∃ rest, Spec.lineNumber (splitArgs xs).1 = some (v, rest) ∧ spaces rest = (splitArgs y).1) ∧
      AfterNumber xs y ∧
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

/-- GOTO and RETURN with an explicit target share the same destination parser. -/
theorem gotoTarget (correction : Correction) (active : Status s p stop m)
    (next : Cursor stop xs m) (lo : 1160010 ≤ gas) :
    Sim (match Spec.lineNumber (splitArgs xs).1 with
      | some (n,_) => Spec.jump .terminal s p n
      | none => Spec.report .terminal s p.line .syntaxError)
      (exec gas pc%L.gotoArgument m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 4
  obtain ⟨u, a, left, check, saved, args⟩ := next.tests gotoArgument k
  rw [targetPC] at check
  have code : exec (k+4) pc%L.gotoArgument m = _ := check
  rw [code]
  by_cases d : digit (head xs)
  · rw [ite_eq_left d]
    obtain ⟨v, rfl⟩ := splitGas u 1
    obtain ⟨g, b, y, n, spare, number, status, _, small, val, ⟨tail, spec, _⟩, _, _⟩ :=
      readCall (active.keep saved) args d pc%L.seekLine (by omega : 677100 + 29839 ≤ v)
    rw [spec, more (step%L.gotoArgument_16 _)]
    have enter : exec v pc%L.readLineNumber (a.put .X30 pc%L.seekLine) = exec g pc%L.seekLine b := number
    rw [enter]
    exact jump (p := p) status.active status.place small val spare
  · rw [ite_eq_right d, reference_none args.ok d]
    exact correction (active.keep saved) (by omega)

theorem gotoCommand (correction : Correction) : Handle (.keyword .goTo) := by
  intro s p stop gas m xs h start _ cur enough
  obtain ⟨g, t, lo, run, active, next⟩ := argument gotoSpace h cur enough
  change Sim _ (exec _ pc%L.goto m)
  rw [run, Spec.execute, parse_command start (by decide), Spec.Parser.command]
  have target := gotoTarget correction active next (by omega : 1160010 ≤ g)
  cases eq : Spec.lineNumber (splitArgs (spaces xs)).1 with
  | none => rw [eq] at target; exact target
  | some pair =>
    obtain ⟨n,tail⟩ := pair
    rw [eq] at target
    exact target

end GWBasic.Proofs.Interactive.Entry.Flow
