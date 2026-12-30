import GWBasic.Proofs.Text.Expression.Nested

/-! A parenthesized expression and a numeric conversion have the
same control flow up to the point where the operand is converted. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Group
open Spec (NumericType Value Action)
variable {kind : Option NumericType} {zs : Code}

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

end Group

end GWBasic.Proofs.Text.Expression
