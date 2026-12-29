import GWBasic.Proofs.Interactive.Expression.Primary

/-! The shared atom routine implements parsing followed by evaluation
for every reachable input. The caller supplies only the continuation
for a successful value. Warnings and fatal diagnostics are discharged
here, before returning through X28. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {st : Stack} {budget : Nat} {kind : Option NumericType} {finish : Finish}

verify_pc L.atom .. L.atom_20

abbrev Continue (s : Spec.State) (p : Spec.Cursor) (stop : Nat) (xs : Code)
    (dst : Word) (pc : Int64) (budget : Nat) (finish : Finish) : Prop :=
  ∀ {col g ys v t}, Consumed xs ys → Status {s with column := col} p stop t → Cursor stop ys t →
    Reach ys → spaces ys = ys → Holds t v → t.get .X2 = dst → budget + cost ys + 246 ≤ g →
    Sim (finish col v (splitArgs ys).1) (exec g pc t)

private theorem start (h : Status s p stop m) (cur : Cursor stop xs m)
    (shape : Reach xs) (free : spaces xs = xs) (pc : Int64) (gas : Nat) :
    ∃ t, exec (gas+6) pc%L.atom (m.put .X30 pc.toUInt64.toBitVec) = exec gas pc%L.unary t ∧
      Context s p stop ⟨[],m.get .X2,pc,m⟩ xs t ∧ Init t := by
  let a := (m.put .X30 pc.toUInt64.toBitVec).put .X28 pc.toUInt64.toBitVec
  let t := ((((a.put .X6 64000).put .X23 0).put .X17 0).put .X15 2).put .X14 0
  have fr : Frame m t [.X30,.X28,.X6,.X23,.X17,.X15,.X14] := by unfold t a; keep_registers
  refine ⟨t, ?_, ⟨h.keep fr, cur.keep fr, shape, free,
    ⟨bytesAt.nil, fun mem _ => mem.same fr.mem, ?_, fr.reg _ (by decide), ?_⟩, by simpa using Nat.mul_le_mul_left 6 shape.bound⟩, ?_⟩
  · execute_pc L.atom .. L.atom_20
    simp [get_put, t, a]
  · simp [t, get_put]
  · simp [t, a, get_put]
  · constructor <;> simp [t, get_put]

abbrev Keeping (m : CPU.State) (s : Spec.State) (p : Spec.Cursor) (stop : Nat) (xs : Code)
    (dst : Word) (pc : Int64) (budget : Nat) (finish : Finish) : Prop :=
  ∀ {col g ys v t}, Consumed xs ys → Status {s with column := col} p stop t → Cursor stop ys t →
    Reach ys → spaces ys = ys → Holds t v → t.get .X2 = dst → Protected m t → budget + cost ys + 246 ≤ g →
    Sim (finish col v (splitArgs ys).1) (exec g pc t)

theorem atomKeeping (ops : Operators) (h : Status s p stop m) (cur : Cursor stop xs m) (shape : Reach xs)
    (free : spaces xs = xs) (pc : Int64) (base : reserve p + 240 ≤ budget)
    (lo : budget + cost xs + 6 ≤ gas) (k : Keeping m s p stop xs (m.get .X2) pc budget finish) :
    Sim (present s p (full s.work.vars (splitArgs xs).1) finish)
      (exec gas pc%L.atom (m.put .X30 pc.toUInt64.toBitVec)) := by
  obtain ⟨j, rfl⟩ := splitGas gas 6
  obtain ⟨t, run, ctx, init⟩ := start h cur shape free pc j
  rw [run]
  apply chain ops (unary ops primaryCorrect s p stop xs) (fun _ => unary ops primaryCorrect _ p stop _)
    (.outer _ _ _) ctx init base (by omega)
  intro col g ys v a used after out left
  obtain ⟨l, rfl⟩ := splitGas g 4
  obtain ⟨u, step, status, next, held, dest, low⟩ := done after out l
  rw [step]
  exact k used status next after.shape after.free held dest low (by omega)

theorem atom (ops : Operators) (h : Status s p stop m) (cur : Cursor stop xs m) (shape : Reach xs)
    (free : spaces xs = xs) (pc : Int64) (base : reserve p + 240 ≤ budget)
    (lo : budget + cost xs + 6 ≤ gas) (k : Continue s p stop xs (m.get .X2) pc budget finish) :
    Sim (present s p (full s.work.vars (splitArgs xs).1) finish)
      (exec gas pc%L.atom (m.put .X30 pc.toUInt64.toBitVec)) := by
  apply atomKeeping ops h cur shape free pc base lo
  intro col g ys v t used status next src clean held dest _ left
  exact k used status next src clean held dest left

theorem bound (h : Cursor stop xs m) (shape : Reach xs) : cost xs ≤ 778770 := by
  have wt := shape.bound
  have len := h.bound
  unfold cost
  unfold capacity at wt
  omega

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
