import GWBasic.Proofs.Text.Expression.Binary.Strings.Select

/-! A string append fills its destination backwards. The first i bytes of the right string still need copying. -/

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


def cell (p : Word) (i : Nat) := address p + BitVec.ofNat 64 i

theorem cell_pos (small : p.toNat < 256) (bound : i < 256) :
    (cell p i).toNat = 73728 + p.toNat*256 + i := by
  rw [cell,BitVec.toNat_add,address_eq small,BitVec.toNat_ofNat]
  omega

structure Layout (p q : Word) (x y : String) : Prop where
  separate : p.toNat < q.toNat
  right : q.toNat < 256
  short : x.length + y.length < 256
  bytes : ∀ c ∈ (x++y).toList, c.toNat ≤ 255

theorem Layout.small (l : Layout p q x y) : p.toNat < 256 := Nat.lt_trans l.separate l.right

structure Fill (d : MachineData) (p q : Word) (x y : String) (i : Nat) : Prop where
  layout : Layout p q x y
  remaining : i ≤ y.length
  len : HasByte d (address p) (x.length+y.length).toUInt8
  before : ∀ j (h : j < (Variables.chars x).length),
    HasByte d (cell p (j+1)) (Variables.chars x)[j]
  after : ∀ j (h : j < (Variables.chars y).length), i ≤ j →
    HasByte d (cell p (x.length+(j+1))) (Variables.chars y)[j]
  src : ∀ j (h : j < (Variables.chars y).length),
    HasByte d (cell q (j+1)) (Variables.chars y)[j]

theorem length_chars (s : String) : (Variables.chars s).length = s.length := by
  simp [Variables.chars,String.length_toList]

theorem Fill.finish (fill : Fill d p q x y 0) : StringAt d p (x++y) := by
  have len := length_chars x
  refine ⟨fill.layout.small,by simpa using fill.layout.short,fill.layout.bytes,?_,?_⟩
  · rw [String.length_append];exact fill.len
  intro j hj
  have eq : Variables.chars (x++y) = Variables.chars x ++ Variables.chars y := by
    simp [Variables.chars]
  rw [List.getElem_of_eq eq]
  by_cases previous : j < (Variables.chars x).length
  · rw [List.getElem_append_left previous];exact fill.before j previous
  · rw [List.getElem_append_right (by omega)]
    have endPos : j - (Variables.chars x).length < (Variables.chars y).length := by
      rw [eq,List.length_append] at hj;omega
    have read := fill.after _ endPos (Nat.zero_le _)
    rw [show x.length + (j - (Variables.chars x).length + 1) = j+1 by omega] at read
    exact read

end GWBasic.Proofs.Text.Expression.Binary.Strings
