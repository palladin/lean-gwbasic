import GWBasic.Proofs.Text.Expression.Binary.Strings.Suffix

/-! The loop stops when either suffix is empty. A shorter first string branches to lesserValue. -/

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

variable {cs ds : List Char} {c f : Char} {o : Ordering}


verify_text L.compareBytes .. L.compareBytes_16
verify_text L.compareLength .. L.compareLength_4

def decision : Ordering → Int64
  | .lt => textpc%L.lesserValue
  | .eq => textpc%L.compareLength_8
  | .gt => textpc%L.greaterValue

def check : List Char → List Char → Int64
  | [], [] => decision .eq
  | [], _ :: _ => decision .lt
  | _ :: _, [] => decision .gt
  | _ :: _, _ :: _ => textpc%L.compareBytes_16

theorem lengthsPath (scan : Scan s d p q i cs ds) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.compareBytes s (check cs ds) t := by
  let a := compared s .X8 (s.get .X21)
  have le := scan.left.short
  have bound := scan.right.short
  have left : a.equal = true ↔ cs.length = 0 := by
    simp only [a,compared_eq,scan.index,scan.len,beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat]
    omega
  have start := Path.step (textstep%L.compareBytes s)
  simp only [BitVec.shiftLeft_zero] at start
  have fst := start.add (Path.step (textstep%L.compareBytes_4 a))
  simp only [left] at fst
  cases cs with
  | nil =>
    rw [ite_eq_left (by simp)] at fst
    let c := compared a .X21 (a.get .X22)
    have cmp := Path.step (textstep%L.compareLength a)
    simp only [BitVec.shiftLeft_zero] at cmp
    have path := (fst.add cmp).add (Path.step (textstep%L.compareLength_4 c))
    have less : (!c.ge) = true ↔ ds.length ≠ 0 := by
      simp only [c,a,compared_ge,get_compared,Bool.not_eq_true',decide_eq_false_iff_not,
        scan.len,scan.size,BitVec.le_def,BitVec.toNat_ofNat,List.length_nil]
      omega
    simp only [less] at path
    cases ds with
    | nil =>
      rw [ite_eq_right (by simp)] at path
      exact ⟨c,Frame.refl.cmp.cmp,path⟩
    | cons =>
      rw [ite_eq_left (by simp)] at path
      exact ⟨c,Frame.refl.cmp.cmp,path⟩
  | cons =>
    rw [ite_eq_right (by simp)] at fst
    let c := compared a .X8 (a.get .X22)
    have cmp := Path.step (textstep%L.compareBytes_8 a)
    simp only [BitVec.shiftLeft_zero] at cmp
    have path := (fst.add cmp).add (Path.step (textstep%L.compareBytes_12 c))
    have right : c.equal = true ↔ ds.length = 0 := by
      simp only [c,a,compared_eq,get_compared,scan.index,scan.size,beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat]
      omega
    simp only [right] at path
    cases ds with
    | nil =>
      rw [ite_eq_left (by simp)] at path
      exact ⟨c,Frame.refl.cmp.cmp,path⟩
    | cons =>
      rw [ite_eq_right (by simp)] at path
      exact ⟨c,Frame.refl.cmp.cmp,path⟩

end GWBasic.Proofs.Text.Expression.Binary.Strings
