import GWBasic.Proofs.Interactive.Expression.Trailing

/-! Continuations for the three stack operations. Conversions emit
a warning before checking for another operator or a closing ')'. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter trailingError)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {st : Stack} {budget : Nat} {kind : Option NumericType} {finish : Finish}

verify_pc L.popOperator_32 .. L.popOperator_48

def opcode : Option NumericType → UInt8
  | none => 40
  | some k => (bytes k).toUInt8

theorem resumeMinus (h : Context s p stop (st.push 45) ys m) (val : Holds m v)
    (used : Consumed xs ys) (clean : operator (splitArgs ys).1 = false)
    (base : reserve p ≤ budget) (lo : budget + cost ys + 679 ≤ gas)
    (k : Success s p stop st xs budget finish) :
    Sim (finish s.column v.negate (splitArgs ys).1) (exec gas pc%L.popOperator m) := by
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+363+8 := ⟨gas-371, by omega⟩
  obtain ⟨u, run, ctx, held, _⟩ := pop h val (j+363)
  obtain ⟨g, t, fuel, step, fr, out⟩ := Conversion.negate held j
  rw [run, ite_eq_left rfl, step]
  have result := resolved (ctx.keep fr) out used base (by omega : budget + cost ys + 308 ≤ g) finish k
  rw [check, ite_eq_right (by simp [clean])] at result
  exact result

private theorem coerce {dest : NumericType} (h : Context s p stop st ys m) (val : Holds m v)
    (code : m.get .X8 = width dest) (used : Consumed xs ys)
    (base : reserve p ≤ budget) (lo : budget + cost ys + 711 ≤ gas)
    (k : Success s p stop st xs budget finish) :
    Sim (present s p ((v.coerceTo dest).bind (check (splitArgs ys).1)) finish)
      (exec gas pc%L.popOperator_52 m) := by
  obtain ⟨j, rfl⟩ := splitGas gas 403
  obtain ⟨g, t, fuel, result⟩ := Conversion.atomSite.run val code j
  generalize v.coerceTo dest = r at result ⊢
  cases result with
  | ok fr out step =>
    rw [step]
    exact resolved (h.keep fr) out used base (by omega) finish k
  | error fr step =>
    rw [step]
    exact diagnostic .overflow (h.status.keep fr) (by omega)
  | warning fr col out step =>
    rw [step]
    apply Match.output
    exact resolved (h.zero fr col) out used base (by omega) finish k

private theorem atClose (h : Context s p stop st (.char ')' :: ys) m) (val : Holds m v)
    (code : m.get .X8 = CPU.widen (opcode kind)) (used : Consumed xs (.char ')' :: ys))
    (base : reserve p ≤ budget) (lo : budget + cost (.char ')' :: ys) + 260 ≤ gas)
    (k : Success s p stop st xs budget finish) :
    Sim (present s p (close kind (v, (splitArgs (.char ')' :: ys)).1)) finish)
      (exec gas pc%L.popOperator_40 m) := by
  have ate := Consumed.one (.char ')') ys
  have diff := ate.skip h.cur.ok.tail
  have all := used.trans ate.spaces
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+2+5+leading (packed ys)*5+2 :=
    ⟨gas-(9+leading (packed ys)*5), by omega⟩
  obtain ⟨a, read, fr, cur⟩ := nextCall h.cur.toBuffer h.cur.ptr rfl pc%L.popOperator_44 (j+2)
  change exec (j+2+5+leading (packed ys)*5+1) pc%L.nextChar (m.put .X30 pc%L.popOperator_44) = _ at read
  have ctx := h.move fr cur h.shape.tail.spaces (spaces_twice ys) ate.spaces.suffix
  have val' := val.frame fr
  have op := (fr.reg .X8 (by decide)).trans code
  rw [more (step%L.popOperator_40 _), read, split_cons _ (by decide) (by decide) (by decide)]
  dsimp only
  execute_pc L.popOperator_44 .. L.popOperator_48
  have cmp : Frame a (compared a .X8 40) [] := Frame.refl.cmp
  cases kind with
  | none =>
    rw [close.eq_1, ← show (splitArgs (spaces ys)).1 = spaces (splitArgs ys).1 by rw [split_spaces]]
    rw [ite_eq_left (by rw [compared_eq, op]; rfl)]
    exact resolved (ctx.keep cmp) (val'.frame cmp) all base (by omega) finish k
  | some dest =>
    rw [close.eq_2, ← show (splitArgs (spaces ys)).1 = spaces (splitArgs ys).1 by rw [split_spaces]]
    have ne : CPU.widen (opcode (some dest)) ≠ 40 := by cases dest <;> decide
    rw [ite_eq_right (by rw [compared_eq, op, beq_iff_eq]; exact ne)]
    exact coerce (dest := dest) (ctx.keep cmp) (val'.frame cmp)
      (by rw [cmp.reg _ (by decide), op]; cases dest <;> rfl) all base (by omega) k

theorem resumeClose (h : Context s p stop (st.push (opcode kind)) ys m) (val : Holds m v)
    (used : Consumed xs ys) (base : reserve p ≤ budget) (lo : budget + cost ys + 270 ≤ gas)
    (k : Success s p stop st xs budget finish) :
    Sim (present s p (close kind (v, (splitArgs ys).1)) finish) (exec gas pc%L.popOperator m) := by
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+2+8 := ⟨gas-10, by omega⟩
  obtain ⟨u, run, ctx, held, op⟩ := pop h val (j+2)
  have no : opcode kind ≠ 45 := by cases kind with
    | none => decide
    | some k => cases k <;> decide
  rw [run, ite_eq_right no]
  execute_pc L.popOperator_32 .. L.popOperator_36
  have fr : Frame u (compared u .X1 41) [] := Frame.refl.cmp
  have test : (!(compared u .X1 41).equal) = true ↔ head ys ≠ 41 := by
    rw [compared_eq, ctx.cur.val]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    exact not_congr (Scan.byte_eq (v := 41))
  by_cases eq : head ys = 41
  · rw [ite_eq_right (by rw [test]; exact fun ne => ne eq)]
    obtain ⟨zs, rfl⟩ := (head_char (b := 41) ctx.cur.ok (by decide) (by decide)).mp eq
    change budget + cost (.char ')' :: zs) + 270 ≤ _ at lo
    exact atClose (ctx.keep fr) (held.frame fr) ((fr.reg _ (by decide)).trans op) used base (by omega) k
  · rw [ite_eq_left (test.mpr eq), close]
    · exact diagnostic .syntaxError (ctx.status.keep fr) (by omega)
    · intro w zs e
      exact eq ((split_begins (b := 41) ctx.cur.ok (by decide) (by decide) (by decide)
        (by decide)).mpr ⟨zs, congrArg Prod.snd e⟩)

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
