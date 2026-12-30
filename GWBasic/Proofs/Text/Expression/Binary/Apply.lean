import GWBasic.Proofs.Text.Expression.Binary.Restore
import GWBasic.Proofs.Text.Expression.Binary.Push
import GWBasic.Proofs.Text.Expression.Binary.Enter

/-! Isolate the typed operation from parsing, the stack protocol, and evaluation of the next operand. -/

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

open Interactive.Entry (Writes compared compared_eq get_compared get_write byte_widen)
open Control.Path (exec nextRegs)
open Control.Path renaming more → silent
open ImageIndex (opcode codeSize)
variable {i : Nat} {word : Word}

open Interactive.Entry.Packed (width clobbered)
open Interactive.Entry.Packed renaming bytes → byteCount
variable {left right : Datum} {value : Spec.Value}


def Result (P : Invariant) (w shadow : Spec.Workspace)
    (r : Fragment) (loc : Option Nat) (lines : List Spec.Line) (last : Nat) (dst : Int64)
    (st : Stack) (n : Nat) (xs : Code) (pending : Spec.Pending) (k : Action.Done Datum) : Prop :=
  ∀ {env s m v gas}, Top w env shadow r loc lines last dst st n xs textpc%L.atomReady s m →
    ValueAt st.floor n s m.data v → budget st xs ≤ gas →
    Matches (Related P) (k env (env.state w pending) v)
      (Console.cycle .terminal gas (.running none m))

def Apply (P : Invariant) : Prop :=
  ∀ {w shadow env r loc lines last dst st a n xs s m left right op gas}
    (pending : Spec.Pending) (k : Action.Done Datum),
    Top w env shadow r loc lines last dst st n xs textpc%L.reduceTyped s m →
    ValueAt st.floor a s m.data left → Right a n s m.data right →
    s.get .X8 = CPU.widen (byte op) → a ≤ n → budget st xs + 31882 ≤ gas →
    Result P w shadow r loc lines last dst st n xs pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.apply op left right) k)
      (Console.cycle .terminal gas (.running none m))

theorem budget_save (st : Stack) (v : Datum) (word : Word) (n : Nat) (op : Infix) (xs : Code) :
    budget (save st v word n op) xs = budget st xs + 32000 := by
  simp only [budget,save,prior,Stack.push]
  omega

theorem operands (h : Top w env shadow r loc lines last dst (save st left word a op) n xs
      textpc%L.atomReady s m)
    (val : ValueAt a n s m.data right) (limits : Bounds st left word a)
    (done : Finished (rank op+1) xs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs textpc%L.reduceTyped t u ∧
      ValueAt st.floor a t u.data left ∧ Right a n t u.data right ∧ t.get .X8 = CPU.widen (byte op) ∧
      a ≤ n ∧ Console.cycle .terminal (gas+118) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨i,b,c,lo,before,ret,x⟩ := reduce h val done (gas+73)
  obtain ⟨j,rfl⟩ := splitGas i 72
  obtain ⟨k,t,q,le,middle,lhs,rhs,tag,count,y⟩ := restore before ret limits j
  obtain ⟨g,rfl⟩ := splitGas k 1
  obtain ⟨u,last,kept,z⟩ := middle.machine.step (textstep%L.sumReduce_52 t) g
  have fr : Frame t t [] := Frame.refl
  exact ⟨g,t,u,by omega,middle.move fr last kept,lhs.keep fr kept,rhs.keep fr kept,tag,count,
    (x.trans y).trans z⟩

end Binary

end GWBasic.Proofs.Text.Expression
