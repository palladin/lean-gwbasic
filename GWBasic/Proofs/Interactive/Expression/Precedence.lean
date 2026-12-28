import GWBasic.Proofs.Interactive.Expression.Restore

/-! A group can start either precedence level. A pending sum can start
a product, but a pending product has to reduce before the next operator. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token Value BinaryOp)
open Spec.Parser (Level operator?)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {stop : Nat}
  {xs ys : Code} {v : Value} {st : Stack}
  {level : Level}

inductive LevelStack : Level → Stack → Prop
  | group {level : Level} {st : Stack} (out : OuterStack st) : LevelStack level st
  | sum {st : Stack} {v : Value} {op : BinaryOp} (ne : op ≠ .times) : LevelStack .product (st.save v op)

/-- At the sum level the preceding product has already consumed all stars. -/
def TermReady (level : Level) (xs : Code) := level = .sum → head xs ≠ 42

def accepts : Level → UInt8 → Prop
  | .sum, b => b = 43 ∨ b = 45
  | .product, b => b = 42

instance (l : Level) (b : UInt8) : Decidable (accepts l b) := by
  cases l <;> unfold accepts <;> infer_instance

def infixToken : BinaryOp → Token
  | .plus => .char '+'
  | .minus => .char '-'
  | .times => .char '*'

theorem beginsOp (ok : Store.CodeOK ys) (test : accepts level (head ys)) :
    ∃ op tail, ys = infixToken op :: tail ∧ (op = .times ↔ level = .product) := by
  cases level with
  | product =>
    obtain ⟨tail,eq⟩ := (head_char (b := 42) ok (by decide) (by decide)).mp test
    exact ⟨.times,tail,eq,by decide⟩
  | sum =>
    rcases test with test | test
    · obtain ⟨tail,eq⟩ := (head_char (b := 43) ok (by decide) (by decide)).mp test
      exact ⟨.plus,tail,eq,by decide⟩
    · obtain ⟨tail,eq⟩ := (head_char (b := 45) ok (by decide) (by decide)).mp test
      exact ⟨.minus,tail,eq,by decide⟩

theorem noOp (ok : Store.CodeOK ys) (test : ¬ accepts level (head ys)) :
    operator? level (splitArgs ys).1 = none := by
  cases level with
  | product =>
    have ne : ¬ ∃ tail, (splitArgs ys).1 = .char '*' :: tail :=
      mt (split_begins (b := 42) ok (by decide) (by decide) (by decide) (by decide)).mpr test
    generalize (splitArgs ys).1 = args at ne ⊢
    cases args with
    | nil => rfl
    | cons x tail =>
      cases x with
      | char c =>
        have star : c ≠ '*' := fun e => ne ⟨_,by rw [e]⟩
        simp [operator?,star]
      | _ => rfl
  | sum =>
    change ¬ (head ys = 43 ∨ head ys = 45) at test
    have a : ¬ ∃ tail, (splitArgs ys).1 = .char '+' :: tail :=
      mt (split_begins (b := 43) ok (by decide) (by decide) (by decide) (by decide)).mpr
        (not_or.mp test).1
    have b : ¬ ∃ tail, (splitArgs ys).1 = .char '-' :: tail :=
      mt (split_begins (b := 45) ok (by decide) (by decide) (by decide) (by decide)).mpr
        (not_or.mp test).2
    generalize (splitArgs ys).1 = args at a b ⊢
    cases args with
    | nil => rfl
    | cons x tail =>
      cases x with
      | char c =>
        have ap : c ≠ '+' := fun e => a ⟨_,by rw [e]⟩
        have bp : c ≠ '-' := fun e => b ⟨_,by rw [e]⟩
        simp [operator?,ap,bp]
      | _ => rfl

theorem selectSum (h : Context s p stop st xs m) (val : Holds m v)
    (boundary : LevelStack .sum st) (ready : TermReady .sum xs) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+17) pc%L.atomReady m =
        exec g (if accepts .sum (head xs) then pc%L.sumPush else pc%L.popOperator) t ∧
      Context s p stop st xs t ∧ Holds t v := by
  cases boundary with
  | group out =>
    obtain ⟨g,u,fg,run,ctx,held⟩ := testProduct h val out (gas+5)
    rw [ite_eq_right (ready rfl)] at run
    obtain ⟨i,rfl⟩ := splitGas g 5
    obtain ⟨g,t,fuel,step,after,ans⟩ := testSum ctx held i
    exact ⟨g,t,by omega,run.trans step,after,ans⟩

theorem selectInfix (h : Context s p stop st xs m) (val : Holds m v)
    (boundary : LevelStack level st) (ready : TermReady level xs) (test : accepts level (head xs))
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+17) pc%L.atomReady m = exec g pc%L.sumPush t ∧
      Context s p stop st xs t ∧ Holds t v := by
  cases level with
  | sum =>
    obtain ⟨g,t,lo,run,ctx,out⟩ := selectSum h val boundary ready gas
    rw [ite_eq_left test] at run
    exact ⟨g,t,lo,run,ctx,out⟩
  | product =>
    change head xs = 42 at test
    cases boundary with
    | group base =>
      obtain ⟨g,t,lo,run,ctx,out⟩ := testProduct h val base (gas+5)
      rw [ite_eq_left test] at run
      exact ⟨g,t,by omega,run,ctx,out⟩
    | sum ne =>
      obtain ⟨g,t,lo,run,ctx,out⟩ := peekFrame h val gas
      rw [ite_eq_left ⟨test,ne⟩] at run
      exact ⟨g,t,lo,run,ctx,out⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
