import GWBasic.Proofs.Text.Expression.Binary.Strings.Lengths

/-! Dispatch strings by the stored operator byte. Concatenation and six relations are the only successful cases. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Strings

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared byte_widen)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code)
open Spec.Expression (Infix)
open Spec.Session (perform)
open High (Mapped HasByte writeByte)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {p q : Word} {b : UInt8} {x y : String} {op : Infix}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


open Interactive.Entry hiding exec more
private theorem more {t : CPU.State} {pc dst : Int64} {gas : Nat} {s : CPU.State}
    (step : Block.atInstruction pc s = .ok (.internal,located dst t))
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) : exec (gas+1) pc s = exec gas dst t :=
  silent step (by simp [Control.Path.region,plain])

verify_text L.stringLeft_28 .. L.stringLeft_64

private def tests : List Test.Case := [
  ⟨.eq,43,textpc%L.concatenate⟩,
  ⟨.lt,60,textpc%L.typeMismatch⟩,
  ⟨.lt,63,textpc%L.stringRelation⟩,
  ⟨.lt,121,textpc%L.typeMismatch⟩,
  ⟨.ge,124,textpc%L.typeMismatch⟩]

private theorem branches : Test.Checks exec .X8 textpc%L.stringRelation textpc%L.stringLeft_28 tests := by
  text_chain L.stringLeft_28 to L.stringRelation

def route : Infix → Int64
  | .arithmetic .plus => textpc%L.concatenate
  | .arithmetic (.test _) => textpc%L.stringRelation
  | _ => textpc%L.typeMismatch

theorem target (op : Infix) :
    Test.select textpc%L.stringRelation (CPU.widen (byte op)) tests = route op := by
  cases op with
  | arithmetic op => cases op <;> first | decide +kernel | rename_i rel; cases rel <;> decide +kernel
  | _ => decide +kernel

theorem select (h : Top w env shadow r loc lines last dst st n xs textpc%L.stringLeft_8 s m)
    (lhs : ValueAt st.floor a s m.data (.str x)) (rhs : Right a n s m.data (.str y))
    (tag : s.get .X8 = CPU.widen (byte op)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs (route op) t u ∧
      Pair st.floor n t u.data x y ∧ t.get .X8 = CPU.widen (byte op) ∧
      Console.cycle .terminal (gas+15) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨c,b,before,vals,opCode,first⟩ := lengths h lhs rhs tag (gas+10)
  obtain ⟨t,fr,path⟩ := Path.test branches c
  rw [opCode,target] at path
  obtain ⟨g,u,le,atEnd,upper,second⟩ := before.machine.walk path gas
  exact ⟨g,t,u,le,before.move fr atEnd upper,vals.keep fr upper,(fr.reg _ (by decide)).trans opCode,
    first.trans second⟩

end GWBasic.Proofs.Text.Expression.Binary.Strings
