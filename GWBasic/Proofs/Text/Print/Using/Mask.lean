import GWBasic.Proofs.Text.Print.Using.Pattern

/-! Split the mask into a literal prefix, a run of hashes, an optional decimal part and the remaining literal characters. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}
open Expression.Calls (Space Slot)
open Spec.Text (Field)
variable {fmt : Field}

open ImageIndex (opcode codeSize)
variable {pat : Pattern} {off cols col : Nat} {str : String}

open Entry.Flow (head packed size)
open Entry.Store.Extended (CodeOK)
open Entry.Packed (Holds)
open Statement (Fragment Cursor)
open Expression (Stack args rest budget Input Success Top Consumed)
open Expression.Temps (Kept Count skipCost)
open Spec (Code Datum)
open Spec.Session (perform lift)
open Evaluation (Focus)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {stop : Nat} {xs ys raw tail : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}

variable {mask : String} {ls : List Char}


def literal (cs : List Char) := cs.takeWhile (· != '#')
def atField (cs : List Char) := cs.drop (literal cs).length
def hashes (cs : List Char) := (cs.takeWhile (· == '#')).length
def afterWhole (cs : List Char) := cs.drop (hashes cs)
def decimals (ds : List Char) := if ds.head? == some '.' then 1 + hashes ds.tail else 0
def fieldWidth (cs : List Char) := hashes cs + decimals (afterWhole cs)
def afterField (cs : List Char) := (afterWhole cs).drop (decimals (afterWhole cs))

def formatOf (ls : List Char) : Field :=
  let cs := atField ls
  ⟨String.ofList (literal ls),decimals (afterWhole cs) - 1,fieldWidth cs,String.ofList (afterField cs)⟩

theorem hashCount (c : Char) (cs : List Char) :
    hashes (c::cs) = if c = '#' then hashes cs + 1 else 0 := by
  simp only [hashes,List.takeWhile_cons,beq_iff_eq]
  split <;> rfl

theorem nextHash (cs : List Char) : afterWhole ('#'::cs) = afterWhole cs := by
  simp [afterWhole,hashCount]

theorem literalStep (c : Char) (cs : List Char) :
    literal (c::cs) = if c = '#' then [] else c :: literal cs := by
  by_cases eq : c = '#' <;> simp [eq,literal]

theorem found (cs : List Char) : atField cs = [] ∨ ∃ ds, atField cs = '#'::ds := by
  induction cs with
  | nil => exact .inl rfl
  | cons c cs ih =>
    by_cases h : c = '#'
    · subst c;exact .inr ⟨cs,rfl⟩
    simpa [atField,literalStep,h] using ih

theorem fieldBound (cs : List Char) : fieldWidth cs ≤ cs.length := by
  have bound : hashes cs ≤ cs.length := (List.takeWhile_prefix _).length_le
  have extra : ∀ ds, decimals ds ≤ ds.length := by
    intro ds
    cases ds with
    | nil => exact Nat.le_refl _
    | cons c ds =>
      have : hashes ds ≤ ds.length := (List.takeWhile_prefix _).length_le
      simp only [decimals,List.tail_cons,List.length_cons]
      split <;> omega
  have := extra (afterWhole cs)
  rw [afterWhole,List.length_drop] at this
  unfold fieldWidth afterWhole
  omega

def pattern (key : Word) (mask : String) (ok : fieldWidth (atField mask.toList) ≤ 24) : Pattern := by
  let ls := mask.toList
  let cs := atField ls
  refine ⟨key,mask,formatOf ls,(literal ls).length + fieldWidth cs,?_,?_,?_,?_,ok⟩
  · have eq : literal ls ++ ls.dropWhile (· != '#') = ls := List.takeWhile_append_dropWhile
    simp only [formatOf,String.toList_ofList,String.length_ofList]
    change literal ls = ls.take (literal ls).length
    conv => rhs; arg 2; rw [←eq]
    rw [List.take_left]
  · simp only [formatOf,String.toList_ofList,afterField,afterWhole,atField,fieldWidth,cs,ls,
      List.drop_drop,Nat.add_assoc]
  · have : (literal ls).length ≤ ls.length := (List.takeWhile_prefix _).length_le
    simp only [formatOf,String.length_ofList,afterField,afterWhole,atField,List.length_drop]
    rw [←String.length_toList];change _ ≤ ls.length
    omega
  · simp only [formatOf,ls]
    unfold fieldWidth at ok
    omega


theorem parseMask {s : Spec.State} {e : Spec.Environment} {k : Action.Done Field} :
    perform .terminal s loc e (Spec.Text.field mask) k =
      if atField mask.toList = [] then lift e (Spec.report .terminal s loc .illegal)
      else if fieldWidth (atField mask.toList) ≤ 24 then k e s (formatOf mask.toList)
      else lift e (Spec.report .terminal s loc .illegal) := by
  let cs := atField mask.toList
  have eq : Spec.Text.field mask = (do
      Spec.Action.expect (hashes cs != 0) .illegal
      Spec.Action.expect (fieldWidth cs ≤ 24) .illegal
      return formatOf mask.toList) := rfl
  rw [eq]
  rcases found mask.toList with missed | ⟨ds,hit⟩
  · rw [ite_eq_left missed,show hashes cs = 0 by unfold cs;rw [missed];rfl]
    rfl
  have has : (hashes cs != 0) = true := by simp [cs,hit,hashCount]
  rw [has,ite_eq_right (by rw [hit];simp)]
  by_cases ok : fieldWidth cs ≤ 24
  · rw [decide_eq_true ok,ite_eq_left ok]
    rfl
  rw [decide_eq_false ok,ite_eq_right ok]
  rfl

end GWBasic.Proofs.Text.Print.Using
