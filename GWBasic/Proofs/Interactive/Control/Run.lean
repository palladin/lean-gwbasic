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

verify_pc 4520 .. 4632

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
    ∃ t, exec (gas+1823) 10840 (m.put .X30 pc.toUInt64.toBitVec) = exec gas pc t ∧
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
    Sim (Spec.beginLine .terminal {s with work.vars := []} s.work.lines) (exec gas 4624 m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 1826
  obtain ⟨t, run, act, _, _⟩ := clear h 4628 (k+2)
  change exec (k+1825) 10840 (m.put .X30 4628) = _ at run
  rw [more (at4624 _), run, more (at4628 _), more (at4632 _)]
  have fr : Frame t (t.put .X10 1024) [.X10] := Frame.refl.put (by decide)
  exact beginLine (act.keep fr) (pre := []) rfl (by rw [get_put, ite_eq_left rfl]; rfl) (by omega)

theorem fromLine (rest : Code) (h : Status s p stop m) (small : n ≤ 65529)
    (value : m.get .X17 = .ofNat 64 n) (enough : 678925 ≤ gas) :
    Sim (Spec.jump .terminal {s with work.vars := []} {p with body := rest} n) (exec gas 4616 m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 1825
  obtain ⟨t, run, act, pos, num⟩ := clear h.active 4620 (k+1)
  change exec (k+1824) 10840 (m.put .X30 4620) = _ at run
  rw [more (at4616 _), run, more (at4620 _)]
  exact jump (p := {p with body := rest}) act (h.place.keep pos rfl) small (num.trans value) (by omega)

theorem empty : Test.Chain .X1 4572 4548 (boundaryTests 4624) := by
  test_chain 4548 to 4572

private def tests : List Test.Case :=
  [⟨.eq, 34, 11844⟩, ⟨.eq, 46, 10872⟩, ⟨.lt, 48, 4604⟩, ⟨.lt, 58, 4612⟩]

private theorem branches : Test.Chain .X1 4604 4572 tests := by
  test_chain 4572 to 4604

private theorem target : ∀ b : UInt8, Test.select 4604 (CPU.widen b) tests =
    if b = 34 then 11844 else if b = 46 then 10872 else if digit b then 4612 else 4604 := by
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
    spaces xs = xs → 1245900 + extra p ≤ gas →
    Sim (respond s p (splitArgs xs).2 (expression (splitArgs xs).1)) (exec gas 4604 m)

theorem args (eval : Expression) (correction : Correction) (h : Status s p stop m)
    (cur : Cursor stop xs m) (shape : Reach xs) (free : spaces xs = xs) (enough : 1246000 + extra p ≤ gas) :
    Sim (respond s p (splitArgs xs).2 (runCommand (splitArgs xs).1)) (exec gas 4548 m) := by
  obtain ⟨g, t, left, run, fr, next⟩ := cur.testEnd empty (by omega : 1245994+extra p+6 ≤ gas)
  have active := h.keep fr
  rw [run]
  by_cases none : (splitArgs xs).1 = []
  · rw [ite_eq_left none, none]
    exact all active.active (by omega)
  obtain ⟨k, rfl⟩ := splitGas g 8
  obtain ⟨u, b, spare, branch, kept, after⟩ := next.tests branches k
  rw [target] at branch
  have step : exec (k+8) 4572 t = _ := branch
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
      readCall act after d 4616 (by omega : 678925+29839 ≤ v)
    change exec v 8 (b.put .X30 4616) = _ at call
    rw [ite_eq_left d, num, more (at4612 _), call]
    exact fromLine (splitArgs xs).2 status small val lo
  · rw [ite_eq_right d, reference_none cur.ok d]
    exact eval act after shape free (by omega)

theorem space : DropOne 4520 4548 := by drop_one 4520 to 4548

end Run

theorem runCommand (eval : Run.Expression) (correction : Correction) : Handle (.keyword .run) := by
  intro s p stop gas m xs h start _ cur enough
  obtain ⟨g, t, lo, run, active, next⟩ := argument Run.space h cur enough
  have shape := h.tokens start
  change Sim _ (exec _ 4520 m)
  rw [perform start (by decide), run]
  exact Run.args eval correction active next shape.tail.spaces (spaces_twice xs) lo

end GWBasic.Proofs.Interactive.Entry.Flow
