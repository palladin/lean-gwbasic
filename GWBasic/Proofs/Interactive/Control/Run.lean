import GWBasic.Proofs.Interactive.Control.Data

/-! RUN clears every scalar before seeking the entry point, even when
the target turns out to be missing. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)

open Spec.Parser (command runCommand)
open Reader (digit)

verify_pc L.run .. L.runAll_8

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

def respond (s : Spec.State) (p : Spec.Cursor) (rest : Code) :
    Except Spec.Diagnostic Spec.Statement → Spec.Response
  | .error d => Spec.report .terminal s p.line d
  | .ok st => Spec.executeStatement .terminal s {p with body := rest} st

theorem spaces_twice (xs : Code) : spaces (spaces xs) = spaces xs := by
  have free := space_free xs
  generalize spaces xs = ys at *
  cases ys with
  | nil => rfl
  | cons x ys =>
    have ne : x ≠ .char ' ' := fun e => free ys (by rw [e])
    simp [spaces, ne]

theorem perform {k : Spec.Keyword}
    (start : Spec.Parser.skipSeparators p.body = .keyword k :: xs)
    (plain : k ≠ .rem ∧ k ≠ .data) :
    Spec.execute .terminal s p =
      respond s p (splitArgs (spaces xs)).2 (command k (splitArgs (spaces xs)).1) := by
  rw [Spec.execute, parse_command start plain]
  cases command k (splitArgs (spaces xs)).1 <;> rfl

namespace Run

theorem clear (h : Active s loc m) (pc : Int64) (gas : Nat) :
    ∃ t, exec (gas+1823) pc%L.clearVariables (m.put .X30 pc.toUInt64.toBitVec) = exec gas pc t ∧
      Active {s with work.vars := []} loc t ∧ t.get .X10 = m.get .X10 ∧ t.get .X17 = m.get .X17 := by
  let a := m.put .X30 pc.toUInt64.toBitVec
  have act := h.link pc.toUInt64.toBitVec
  have fit := h.stored.capacity
  rw [← program_size] at fit
  obtain ⟨t, run, mem, saved⟩ := Store.erased (s := a) fit act.stored.current act.limit act.stored.listing gas
  rw [show CPU.returnPC a .X30 = pc by unfold CPU.returnPC a; rw [get_put, ite_eq_left rfl]] at run
  have keep : Frame m a [.X30] := Frame.refl.put (by decide)
  refine ⟨t, run, ⟨⟨h.valid.toListing, h.valid.size, h.valid.order, h.valid.current⟩, mem,
    (saved _ (by decide)).trans act.limit, h.width, (saved _ (by decide)).trans act.column,
    (saved _ (by decide)).trans act.direct, ?_⟩, (saved _ (by decide)).trans (keep.reg _ (by decide)),
    (saved _ (by decide)).trans (keep.reg _ (by decide))⟩
  exact fun n eq => ⟨(act.location n eq).1, (saved _ (by decide)).trans (act.location n eq).2⟩

theorem all (h : Active s loc m) (enough : 15613 ≤ gas) :
    Sim (Spec.beginLine .terminal {s with work.vars := []} s.work.lines) (exec gas pc%L.runAll m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 1826
  obtain ⟨t, run, act, _, _⟩ := clear h pc%L.runAll_4 (k+2)
  change exec (k+1825) pc%L.clearVariables (m.put .X30 pc%L.runAll_4) = _ at run
  rw [more (step%L.runAll _), run, more (step%L.runAll_4 _), more (step%L.runAll_8 _)]
  have fr : Frame t (t.put .X10 1024) [.X10] := Frame.refl.put (by decide)
  exact beginLine (act.keep fr) (pre := []) rfl (by rw [get_put, ite_eq_left rfl]; rfl) (by omega)

theorem fromLine (rest : Code) (h : Status s p stop m) (small : n ≤ 65529)
    (value : m.get .X17 = .ofNat 64 n) (enough : 678925 ≤ gas) :
    Sim (Spec.jump .terminal {s with work.vars := []} {p with body := rest} n) (exec gas pc%L.runFrom_4 m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 1825
  obtain ⟨t, run, act, pos, num⟩ := clear h.active pc%L.runFrom_8 (k+1)
  change exec (k+1824) pc%L.clearVariables (m.put .X30 pc%L.runFrom_8) = _ at run
  rw [more (step%L.runFrom_4 _), run, more (step%L.runFrom_8 _)]
  exact jump (p := {p with body := rest}) act (h.place.keep pos rfl) small (num.trans value) (by omega)

theorem empty : Test.Chain .X1 pc%L.runArgument_24 pc%L.runArgument (boundaryTests pc%L.runAll) := by
  test_chain L.runArgument to L.runArgument_24

private def tests : List Test.Case :=
  [⟨.eq, 34, pc%L.fileError⟩, ⟨.eq, 46, pc%L.syntax⟩, ⟨.lt, 48, pc%L.runType⟩, ⟨.lt, 58, pc%L.runFrom⟩]

private theorem branches : Test.Chain .X1 pc%L.runType pc%L.runArgument_24 tests := by
  test_chain L.runArgument_24 to L.runType

private theorem target : ∀ b : UInt8, Test.select pc%L.runType (CPU.widen b) tests =
    if b = 34 then pc%L.fileError else if b = 46 then pc%L.syntax else if digit b then pc%L.runFrom else pc%L.runType := by
  decide +kernel

def expression (args : Code) : Except Spec.Diagnostic Spec.Statement := do
  let (arg, _) ← Spec.Parser.expression args
  return .runExpression arg

theorem other (ne : xs ≠ []) (file : ¬begins (.char '"') xs) (dot : ¬begins (.char '.') xs) :
    runCommand xs = match Spec.lineNumber xs with
      | some (n, _) => .ok (.run (some n))
      | none => expression xs := by
  rw [runCommand]
  · cases Spec.lineNumber xs <;> rfl
  · exact ne
  · exact fun _ eq => file ⟨_, eq⟩
  · exact fun _ eq => dot ⟨_, eq⟩

def Expression : Prop :=
  ∀ {s p stop gas m xs}, Status s p stop m → Cursor stop xs m → Reach xs →
    spaces xs = xs → 2245900 + extra p ≤ gas →
    Sim (respond s p (splitArgs xs).2 (expression (splitArgs xs).1)) (exec gas pc%L.runType m)

theorem args (eval : Expression) (correction : Correction) (h : Status s p stop m)
    (cur : Cursor stop xs m) (shape : Reach xs) (free : spaces xs = xs) (enough : 2246000 + extra p ≤ gas) :
    Sim (respond s p (splitArgs xs).2 (runCommand (splitArgs xs).1)) (exec gas pc%L.runArgument m) := by
  obtain ⟨g, t, left, run, fr, next⟩ := cur.testEnd empty (by omega : 2245994+extra p+6 ≤ gas)
  have active := h.keep fr
  rw [run]
  by_cases none : (splitArgs xs).1 = []
  · rw [ite_eq_left none, none]
    exact all active.active (by omega)
  obtain ⟨k, rfl⟩ := splitGas g 8
  obtain ⟨u, b, spare, branch, kept, after⟩ := next.tests branches k
  rw [target] at branch
  have step : exec (k+8) pc%L.runArgument_24 t = _ := branch
  have act := active.keep kept
  rw [ite_eq_right none, step]
  have quote : head xs = 34 ↔ begins (.char '"') (splitArgs xs).1 :=
    split_begins (b := 34) cur.ok (by decide) (by decide) (by decide) (by decide)
  have point : head xs = 46 ↔ begins (.char '.') (splitArgs xs).1 :=
    split_begins (b := 46) cur.ok (by decide) (by decide) (by decide) (by decide)
  by_cases file : head xs = 34
  · obtain ⟨_, eq⟩ := quote.mp file
    rw [ite_eq_left file, eq]
    exact report (d := .file) act.active (.inl (by decide)) (by omega)
  rw [ite_eq_right file]
  by_cases dot : head xs = 46
  · obtain ⟨_, eq⟩ := point.mp dot
    rw [ite_eq_left dot, eq]
    exact correction act (by omega)
  rw [ite_eq_right dot, other none (mt quote.mpr file) (mt point.mpr dot)]
  by_cases d : digit (head xs)
  · obtain ⟨v, rfl⟩ := splitGas u 1
    obtain ⟨g, a, y, n, lo, call, status, _, small, val, ⟨tail, num, _⟩, _, _⟩ :=
      readCall act after d pc%L.runFrom_4 (by omega : 678925+29839 ≤ v)
    change exec v pc%L.readLineNumber (b.put .X30 pc%L.runFrom_4) = _ at call
    rw [ite_eq_left d, num, more (step%L.runFrom _), call]
    exact fromLine (splitArgs xs).2 status small val lo
  · rw [ite_eq_right d, reference_none cur.ok d]
    exact eval act after shape free (by omega)

theorem space : DropOne pc%L.run pc%L.runArgument := by drop_one L.run to L.runArgument

end Run

theorem runCommand (eval : Run.Expression) (correction : Correction) : Handle (.keyword .run) := by
  intro s p stop gas m xs h start _ cur enough
  obtain ⟨g, t, lo, run, active, next⟩ := argument Run.space h cur enough
  have shape := h.tokens start
  change Sim _ (exec _ pc%L.run m)
  rw [perform start (by decide), run]
  exact Run.args eval correction active next shape.tail.spaces (spaces_twice xs) lo

end GWBasic.Proofs.Interactive.Entry.Flow
