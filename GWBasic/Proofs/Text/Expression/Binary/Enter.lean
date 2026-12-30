import GWBasic.Proofs.Text.Expression.Binary.Shift

/-! A weak incoming operator returns to the enclosing parse. For a
tighter operator, reach the packed save site and normalize the right input. -/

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

namespace Binary

open Spec (Op Relation)
open Spec.Expression (infix? Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)
open Interactive.Entry.Flow (head_cons size_cons)
variable {op : Infix} {zs tail : Code} {x y : Token}


def following (w : Spec.Workspace) (fuel prec : Nat) (v : Datum) (op : Infix)
    (xs : Code) : Spec.Action (Datum × Code) := do
  let (b,rest) ← parse w fuel (rank op+1) xs
  Spec.Expression.more w fuel prec (← Spec.Expression.apply op v b) rest

theorem normalize (found : Found r xs op tail ys) :
    following w fuel prec v op tail = following w fuel prec v op (args ys) := by
  have eq : parse w fuel (rank op+1) tail = parse w fuel (rank op+1) (args ys) := by
    cases fuel with
    | zero => rw [parse,parse] <;> simp
    | succ i => rw [parse,parse,found.input.spaces,found.trimmed]
  rw [following,following,eq]

def PushCase (P : Invariant) : Prop :=
  ∀ fuel, (∀ i ≤ fuel, Parse P i) → (∀ i < fuel, More P i) →
    ∀ {w shadow env r loc lines last dst st n zs xs ys prec s m v op gas}
      (pending : Spec.Pending) (k : Success),
    Scope st prec → st.room zs → Consumed zs xs → Input r ys → Consumed xs ys →
    Symbols op xs ys →
    Top w env shadow r loc lines last dst st n xs textpc%L.priority_8 s m →
    ValueAt st.floor n s m.data v → s.get .X5 = CPU.widen (level op) →
    4 * (args xs).length ≤ fuel → budget st xs ≤ gas + 46 →
    Parsed P w shadow r loc lines last dst st zs prec pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (following w fuel prec v op (args ys)) k)
      (Console.cycle .terminal gas (.running none m))

theorem enter (push : PushCase P) : InfixCase P := by
  intro fuel sub earlier w shadow env r loc lines last dst st n zs xs prec s m v gas pending k scope
    room used h val depth enough active cont
  obtain ⟨op,tail,ys,found⟩ := decode h.input active
  rw [Spec.Expression.more,found.source]
  by_cases weak : rank op < prec
  · have done : Finished prec xs := by
      right
      rw [found.level_eq,widen_nat]
      exact weak
    simp only [weak,ite_true]
    exact cont used done h val enough
  simp only [weak,ite_false]
  have pay : 46 ≤ gas := by unfold budget at enough;omega
  obtain ⟨left,rfl⟩ := splitGas gas 46
  obtain ⟨g,t,u,le,atSave,out,tag,x⟩ := shift h val scope found.level_eq (by omega) left
  change Matches (Related P) (perform .terminal _ loc env (following w fuel prec v op tail) k) _
  rw [normalize found,x]
  exact push fuel sub earlier pending k scope room used found.input found.used found.symbols atSave
    out tag depth (by omega) cont

end Binary

end GWBasic.Proofs.Text.Expression
