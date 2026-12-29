import GWBasic.Proofs.Interactive.Expression.Semantics
import GWBasic.Proofs.Interactive.Control.Character
import GWBasic.Proofs.Interactive.Control.Run
import GWBasic.Proofs.Interactive.Listing.Numbers
import GWBasic.Proofs.Interactive.Conversion.Negate

/-! The operator stack grows above all input and program buffers. Its
depth plus the remaining token weight never exceeds the input limit.
X2 saves a possible assignment destination and X28 the return PC. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}

/-- The expression stack starts at 64000. In particular it cannot overwrite
the converted start and limit while a FOR header is being evaluated. -/
def Protected (m t : CPU.State) := ∀ {i bs}, bytesAt m i bs → i + bs.length ≤ 1024 → bytesAt t i bs

theorem Protected.keep {a : CPU.State} (h : Protected a m) (fr : Frame m t rs) :
    Protected a t := fun mem le => (h mem le).same fr.mem

structure Stack where
  ops : List UInt8
  dest : Word
  back : Int64
  initial : CPU.State

def Stack.push (st : Stack) (b : UInt8) : Stack := {st with ops := st.ops ++ [b]}

structure Saved (st : Stack) (m : CPU.State) : Prop where
  bytes : bytesAt m 64000 st.ops
  low : Protected st.initial m
  top : m.get .X6 = .ofNat 64 (64000 + st.ops.length)
  dest : m.get .X2 = st.dest
  back : m.get .X28 = st.back.toUInt64.toBitVec

structure Context (s : Spec.State) (p : Spec.Cursor) (stop : Nat) (st : Stack)
    (xs : Code) (m : CPU.State) : Prop where
  status : Status s p stop m
  cur : Cursor stop xs m
  shape : Reach xs
  free : spaces xs = xs
  saved : Saved st m
  room : st.ops.length + 6 * weight xs ≤ 6 * capacity

structure Init (m : CPU.State) : Prop where
  sign : m.get .X23 = 0
  value : m.get .X17 = 0
  kind : m.get .X15 = 2
  exponent : m.get .X14 = 0

/-- Only the argument prefix is consumed. In particular a colon cannot
be skipped by an expression inside PRINT. -/
structure Consumed (xs ys : Code) : Prop where
  suffix : ys <:+ xs
  weight : Flow.weight ys < Flow.weight xs
  shorter : (splitArgs ys).1.length < (splitArgs xs).1.length
  rest : (splitArgs ys).2 = (splitArgs xs).2
  extent : xs.length + (splitArgs ys).1.length = ys.length + (splitArgs xs).1.length

theorem token_pos (x : Token) : 1 ≤ tokenWeight x := by
  cases x with
  | numeric v => cases v <;> simp [tokenWeight]
  | _ => exact Nat.le_refl _

theorem Consumed.trans (a : Consumed xs ys) (b : Consumed ys tail) : Consumed xs tail :=
  ⟨b.suffix.trans a.suffix, Nat.lt_trans b.weight a.weight, Nat.lt_trans b.shorter a.shorter,
    b.rest.trans a.rest, by have := a.extent; have := b.extent; omega⟩

theorem Consumed.one (x : Token) (xs : Code)
    (colon : x ≠ .char ':' := by decide) (comment : x ≠ .char '\'' := by decide)
    (quote : x ≠ .char '"' := by decide) : Consumed (x :: xs) xs := by
  refine ⟨List.suffix_cons _ _, ?_, ?_, ?_, ?_⟩
  · rw [weight_cons]; have := token_pos x; omega
  · rw [split_cons _ colon comment quote]; exact Nat.lt_succ_self _
  · rw [split_cons _ colon comment quote]

  · rw [split_cons _ colon comment quote]; simp; omega

private theorem spaceExtent (xs : Code) :
    xs.length + (splitArgs (Spec.spaces xs)).1.length =
      (Spec.spaces xs).length + (splitArgs xs).1.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = .char ' '
    · subst x
      rw [split_cons _ (by decide) (by decide) (by decide)]
      simp only [Spec.spaces, List.dropWhile_cons, beq_self_eq_true, ite_true,List.length_cons] at ih ⊢
      omega
    rw [Spec.spaces,List.dropWhile_cons,ite_eq_right (by simpa using h)]

theorem Consumed.spaces (h : Consumed xs ys) : Consumed xs (Spec.spaces ys) := by
  have sub : Spec.spaces ys <:+ ys := List.dropWhile_suffix _
  refine ⟨sub.trans h.suffix, Nat.lt_of_le_of_lt (weight_le sub) h.weight, ?_, ?_, ?_⟩
  · rw [split_spaces]
    exact Nat.lt_of_le_of_lt (List.dropWhile_sublist _).length_le h.shorter
  · rw [split_spaces]; exact h.rest
  · have := h.extent; have := spaceExtent ys; omega

theorem Consumed.drop (h : Consumed xs ys) :
    xs.drop ((splitArgs xs).1.length - (splitArgs ys).1.length) = ys := by
  have eq := h.extent
  obtain ⟨pre,rfl⟩ := h.suffix
  rw [List.length_append] at eq
  rw [show (splitArgs (pre ++ ys)).1.length - (splitArgs ys).1.length = pre.length by omega,
    List.drop_left]

def cost (xs : Code) := 3000 * weight xs + 6 * size xs

theorem Consumed.cost (h : Consumed xs ys) :
    Expression.cost ys + 3000 ≤ Expression.cost xs := by
  have := size_le h.suffix
  have := h.weight
  unfold Expression.cost
  omega

theorem Consumed.skip (h : Consumed xs ys) (ok : Store.CodeOK ys) :
    Expression.cost (Spec.spaces ys) + 3000 + leading (packed ys)*6 ≤ Expression.cost xs := by
  have := h.cost
  have := leading_size ok
  have := weight_le (show Spec.spaces ys <:+ ys from List.dropWhile_suffix _)
  unfold Expression.cost at *
  omega

def reserve (p : Spec.Cursor) := if p.line.isSome then 1160000 else 66000

theorem enough (p : Spec.Cursor) : reserve p + 5880*capacity + 6*2295 + 5000 ≤ 2245900 + extra p := by
  unfold reserve extra
  split <;> decide

theorem diagnostic (d : Diagnostic) (h : Status s p stop m) (gasOk : reserve p ≤ gas) :
    Sim (Spec.report .terminal s p.line d) (exec gas (errorPC d) m) := by
  by_cases plain : d ≠ .syntaxError ∨ p.line = none
  · exact report h.active plain (by unfold reserve at gasOk; split at gasOk <;> omega)
  rw [not_or] at plain
  rw [Classical.byContradiction plain.1]
  apply correction Listing.renderLine h
  cases eq : p.line with
  | none => exact False.elim (plain.2 eq)
  | some => simpa [reserve, eq] using gasOk

variable {st : Stack}

theorem Init.keep (h : Init m) (fr : Frame m t rs)
    (keep : ∀ r ∈ [XReg.X23,.X17,.X15,.X14], r ∉ rs := by decide) : Init t :=
  ⟨(fr.reg _ (keep _ (by decide))).trans h.sign, (fr.reg _ (keep _ (by decide))).trans h.value,
    (fr.reg _ (keep _ (by decide))).trans h.kind, (fr.reg _ (keep _ (by decide))).trans h.exponent⟩

abbrev fixed : List XReg := [.X6,.X2,.X28]
abbrev saved : List XReg := (live ++ [.X10]) ++ fixed
abbrev untouched : List XReg := saved ++ [.X1,.X4]

theorem Saved.keep (h : Saved st m) (fr : Frame m t rs)
    (keep : ∀ r ∈ fixed, r ∉ rs := by decide) : Saved st t :=
  ⟨h.bytes.same fr.mem, Protected.keep h.low fr, (fr.reg _ (keep _ (by decide))).trans h.top,
    (fr.reg _ (keep _ (by decide))).trans h.dest, (fr.reg _ (keep _ (by decide))).trans h.back⟩

theorem Context.move (h : Context s p stop st xs m) (fr : Frame m t rs)
    (cur : Cursor stop ys t) (shape : Reach ys) (free : spaces ys = ys) (sub : ys <:+ xs)
    (keep : ∀ r ∈ Expression.saved, r ∉ rs := by decide) : Context s p stop st ys t :=
  ⟨h.status.keep fr (fun r hr => keep r (List.mem_append_left _ hr)), cur, shape, free,
    h.saved.keep fr (fun r hr => keep r (List.mem_append_right _ hr)),
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 6 (weight_le sub)) _) h.room⟩

theorem Context.keep (h : Context s p stop st xs m) (fr : Frame m t rs)
    (keep : ∀ r ∈ untouched, r ∉ rs := by decide) : Context s p stop st xs t :=
  h.move fr (h.cur.keep fr (keep _ (by decide)) (keep _ (by decide))) h.shape h.free
    (List.suffix_refl _) (fun r hr => keep r (List.mem_append_left _ hr))

theorem Context.zero (h : Context s p stop st xs m) (fr : Frame m t rs)
    (col : t.get .X13 = 0)
    (keep : ∀ r ∈ [XReg.X9,.X11,.X24,.X12,.X10,.X6,.X2,.X28,.X1,.X4], r ∉ rs := by decide) :
    Context {s with column := 0} p stop st xs t := by
  refine ⟨h.status.col fr (by decide) col ?_,
    h.cur.keep fr (keep _ (by decide)) (keep _ (by decide)), h.shape, h.free,
    h.saved.keep fr ?_, h.room⟩
  all_goals
    intro r hr
    apply keep
    simp only [fixed, List.mem_cons, List.not_mem_nil] at hr ⊢
    grind

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
