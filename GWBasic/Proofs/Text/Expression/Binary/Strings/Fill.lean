import GWBasic.Proofs.Text.Expression.Binary.Strings.Join

/-! The length store and every byte store retain all the source data and the suffix already copied. -/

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


theorem apart {p' : Word} {v : UInt8} (h : HasByte d (cell q j) b)
    (small : q.toNat < 256) (bound : j < 256) (sep : p'.toNat ≠ (cell q j).toNat) :
    HasByte (writeByte d p' v) (cell q j) b := by
  have pos := cell_pos small bound
  unfold HasByte
  rw [High.apart _ _ 1 (by omega) (by omega)]
  exact h

theorem different {v : UInt8} (h : HasByte d (cell q j) b)
    (l : Layout p q x y) (bound : j < 256) (idx : i < 256) :
    HasByte (writeByte d (cell p i) v) (cell q j) b := by
  apply apart h l.right bound
  rw [cell_pos l.small idx,cell_pos l.right bound]
  have := l.separate
  omega

theorem Fill.start (left : StringAt d p x) (right : StringAt d q y)
    (lt : p.toNat < q.toNat) (fit : x.length + y.length < 256) :
    Fill (writeByte d (address p) (x.length+y.length).toUInt8) p q x y y.length := by
  have l : Layout p q x y := by
    refine ⟨lt,right.slot,fit,?_⟩
    intro c mem
    rw [String.toList_append,List.mem_append] at mem
    exact mem.elim (left.bytes c) (right.bytes c)
  refine ⟨l,Nat.le_refl _,High.getByte _ _ _,?_,?_,?_⟩
  · intro j hj
    have le := hj
    rw [length_chars] at le
    apply apart (left.chars j hj) l.small (by omega)
    rw [cell_pos l.small (by omega),address_eq l.small];omega
  · intro j hj ge
    rw [length_chars] at hj;omega
  · intro j hj
    have le := hj
    rw [length_chars] at le
    apply apart (right.chars j hj) l.right (by omega)
    rw [cell_pos l.right (by omega),address_eq l.small];omega

theorem Fill.step (h : Fill d p q x y (i+1)) (bound : i < (Variables.chars y).length) :
    Fill (writeByte d (cell p (x.length+(i+1))) (Variables.chars y)[i]) p q x y i := by
  have l := h.layout
  have small := l.small
  have fit := l.short
  have remain := h.remaining
  have idx : x.length+(i+1) < 256 := by omega
  refine ⟨l,by omega,?_,?_,?_,?_⟩
  · have a := cell_pos small idx
    have := address_eq small
    unfold HasByte;rw [High.apart _ _ _ (by omega) (by omega)]
    exact h.len
  · intro j hj
    have le := hj
    rw [length_chars] at le
    apply apart (h.before j hj) small (by omega)
    rw [cell_pos small idx,cell_pos small (by omega)];omega
  · intro j hj ge
    rcases Nat.eq_or_lt_of_le ge with rfl|lt
    · exact High.getByte _ _ _
    have le := hj
    rw [length_chars] at le
    apply apart (h.after j hj lt) small (by omega)
    rw [cell_pos small idx,cell_pos small (by omega)];omega
  · intro j hj
    have le := hj
    rw [length_chars] at le
    exact different (h.src j hj) l (by omega) idx

end GWBasic.Proofs.Text.Expression.Binary.Strings
