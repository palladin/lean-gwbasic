import GWBasic.Proofs.Text.Expression.Nested

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame splitGas leading)
open Kraken.AArch64 (MachineState)
open Interactive.Entry.Flow (packed head size)
open Statement (Fragment)
open Control (Tokens Correction)
open Spec (Code spaces Datum)
open Temps (At Init)
open Spec.Session (perform)
open Spec.Expression (parse primary)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs ys : Code} {P : Invariant} {last : Nat} {a n : Nat} {v : Datum} {fuel : Nat}
  {pending : Spec.Pending} {k : Success} {st : Stack} {b : UInt8}

namespace Group

open Spec (NumericType Action)

variable {kind : Option NumericType} {zs : Code}

/-! A parenthesized expression and a numeric conversion have the
same control flow up to the point where the operand is converted. -/

def code : Option NumericType → UInt8
  | none => 40
  | some .integer => 2
  | some .single => 4
  | some .double => 8

theorem tag (kind : Option NumericType) : Stack.group (code kind) := by
  unfold Stack.group
  cases kind with
  | none => decide
  | some k => cases k <;> decide

def apply (kind : Option NumericType) (v : Datum) (xs : Code) : Spec.Action (Datum × Code) :=
  match kind with
  | none => pure (v,xs)
  | some k => do return (.num (← Spec.Action.liftEval ((← v.number).coerceTo k)),xs)

def result (kind : Option NumericType) (p : Datum × Code) : Spec.Action (Datum × Code) :=
  match p with
  | (v,.char ')'::xs) => apply kind v (spaces xs)
  | _ => throw (.basic .syntaxError)

theorem missing (h : Tokens xs) (bad : head xs ≠ 41) :
    result kind (v,args xs) = throw (.basic .syntaxError) := by
  have no : ¬∃ ts, args xs = .char ')' :: ts := mt (h.begins 41).mpr bad
  rw [result]
  · exact fun _ ts eq => no ⟨ts,(Prod.mk.inj eq).2⟩

def Ready (b : UInt8) (v : Datum) := (Stack.isString v && b != 40) = false

def Applied (P : Invariant) (kind : Option NumericType) : Prop :=
  ∀ {w shadow env r loc lines last dst st n xs ys s m v gas} (pending : Spec.Pending) (k : Success),
    Consumed xs ys →
    Top w env shadow r loc lines last dst st n ys (Stack.dest (code kind)) s m →
    ValueAt st.floor n s m.data v → s.get .X8 = CPU.widen (code kind) → Ready (code kind) v →
    budget st ys + 500 ≤ gas → Next P w shadow r loc lines last dst st xs pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (apply kind v (args ys)) k) (Console.cycle .terminal gas (.running none m))

theorem plain : Applied P none := by
  intro w shadow env r loc lines last dst st n xs ys s m v gas pending k used h val _ _ enough cont
  exact cont used h val (by omega)

theorem mismatch (bad : ¬Ready (code kind) v) (xs : Code) :
    apply kind v xs = throw (.basic .typeMismatch) := by
  cases kind with
  | none => cases v <;> exact False.elim (bad rfl)
  | some k =>
    cases v with
    | str _ => rfl
    | num _ => exact False.elim (bad rfl)

/-! Composing a nested return with the surrounding statement
continuation, including malformed groups and type errors. -/

theorem next (repair : Correction P) (finish : Applied P kind) (used : Consumed xs ys)
    (cont : Next P w shadow r loc lines last dst st xs pending k) :
    Parsed P w shadow r loc lines last dst (st.push (code kind)) ys 0 pending
      (fun e t a => perform .terminal t loc e (result kind a) k) := by
  intro env zs n s m v gas consumed done top val enough
  rw [budget_push] at enough
  obtain ⟨left,rfl⟩ := splitGas gas 67
  obtain ⟨g,t,u,le,h,out,op,x⟩ := Stack.check top val (tag kind) done.all left
  rw [x]
  dsimp only
  have ok := h.input.toTail.toTokens
  by_cases close : head zs = 41
  case neg =>
    rw [missing ok close]
    rw [Stack.closingPC,ite_eq_left close] at h
    exact h.active.syntaxError repair pending (by unfold budget at enough;omega)
  rw [Stack.closingPC,ite_eq_right (not_not_intro close)] at h
  obtain ⟨ts,rfl⟩ : ∃ ts, zs = .char ')' :: ts := Control.Path.symbol ok close
  obtain ⟨_,endPos,start⟩ := h.input.punct (by decide)
  rw [start,result,←trimmed ok.tail]
  by_cases ready : Ready (code kind) v
  case neg =>
    have yes : (Stack.isString v && code kind != 40) = true := by
      unfold Ready at ready
      simpa using ready
    rw [ite_eq_left yes] at h
    rw [mismatch ready]
    exact h.active.fail repair .typeMismatch pending (by unfold budget at enough;omega)
  rw [ite_eq_right (by rw [show (Stack.isString v && code kind != 40) = false from ready];decide)] at h
  have pay : budget st (spaces ts) + 500 + 2 + Temps.skipCost ts ≤ g := by
    have := ok.tail.length
    have := endPos.shorter
    unfold budget at enough ⊢
    rw [show size (.char ')'::ts) = size ts + 1 from rfl] at enough
    unfold Temps.skipCost;omega
  obtain ⟨j,rfl⟩ := splitGas g (2+Temps.skipCost ts)
  obtain ⟨q,a,last,ret,tag,y⟩ := Stack.eat h out op j
  rw [←Nat.add_assoc,y]
  exact finish pending k ((used.trans consumed).trans endPos) last ret tag ready (by omega) cont

/-! Enter a parenthesized expression. The conversion entry also
uses this proof with the destination width in X1. -/

theorem enter (repair : Correction P) (finish : Applied P kind) (sub : Parse P fuel)
    (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n (.char '('::xs) pc s m)
    (init : Init s) (op : Frame s t [.X1]) (ready : At n textpc%L.pushOperator t u)
    (upper : CPU.PreservesUpper m.data u.data) (val : t.get .X1 = CPU.widen (code kind))
    (previous : Consumed ys (spaces xs)) (depth : 4 * (args ys).length ≤ fuel)
    (enough : budget st (.char '('::xs) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st ys pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (parse w fuel 0 (args xs) >>= result kind) k)
      (Console.cycle .terminal gas (.running none u)) := by
  obtain ⟨input,used,_⟩ := h.input.punct (by decide)
  have tail := h.input.toTail.toTokens.tail
  have pay := budget_punct used tail st (code kind)
  obtain ⟨g,rfl⟩ := splitGas gas (11+leading (packed xs)*5)
  obtain ⟨z,y,top,starting,x⟩ := Stack.pushed h init op ready upper val input used g
  rw [←Nat.add_assoc,x,parse_trim w fuel 0 tail input,Action.bind]
  exact sub pending _ top starting (.group st _ (tag kind)) (by have := previous.shorter;omega)
    (by omega) (next repair finish previous cont)

theorem parenthesis (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n (.char '('::xs) textpc%L.pushOperator s m)
    (init : Init s) (depth : 4 * (args (.char '('::xs)).length ≤ fuel)
    (enough : budget st (.char '('::xs) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st (.char '('::xs) pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (primary w (fuel+1) (args (.char '('::xs))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨_,used,start⟩ := h.input.punct (by decide)
  have source : primary w (fuel+1) (.char '('::args xs) =
      (parse w fuel 0 (args xs) >>= result none) := by
    rw [primary]
    congr 1
  rw [start,source]
  exact enter repair plain sub pending k h init Frame.refl h.machine (.refl _) h.cursor.head
    used depth enough cont

end Group
end GWBasic.Proofs.Text.Expression
