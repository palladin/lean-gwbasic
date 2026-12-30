import GWBasic.Proofs.Text.Expression.Binary.Strings.Copy

/-! Reject combined lengths above 255 before the first write. Store a valid length and move to the end of the left operand. -/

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


verify_text L.concatenate .. L.concatenate_8
verify_text L.concatenate_16 .. L.concatenate_16

theorem capacity (h : At n textpc%L.concatenate s m)
    (pair : Pair a n s m.data x y) (gas : Nat) :
    ∃ t u, Frame s t [.X0] ∧ At n (if x.length+y.length > 255 then textpc%L.longString
      else textpc%L.concatenate_12) t u ∧ CPU.PreservesUpper m.data u.data ∧
      t.get .X0 = .ofNat 64 (x.length+y.length) ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let c := s.put .X0 (s.get .X21 + (s.get .X22 <<< 0))
  let t := compared c .X0 256
  have sum : t.get .X0 = .ofNat 64 (x.length+y.length) := by
    simp [t,c,get_put,get_compared,pair.len,pair.size,BitVec.ofNat_add]
  have ge : t.ge = true ↔ x.length+y.length > 255 := by
    change decide (256#64 ≤ t.get .X0) = true ↔ _
    rw [decide_eq_true_eq,sum,BitVec.le_def,BitVec.toNat_ofNat]
    have := pair.left.short
    have := pair.right.short
    change 256 ≤ (x.length+y.length) % 2^64 ↔ _
    omega
  have path := ((silent (gas := 2) (textstep%L.concatenate s)).trans
    (silent (gas := 1) (textstep%L.concatenate_4 c))).trans
    (silent (gas := 0) (textstep%L.concatenate_8 t))
  simp only [ge] at path
  obtain ⟨u,last,k,eq⟩ := h.path path gas
  exact ⟨t,u,(Frame.refl.put (by decide)).cmp,last,k,sum,eq⟩

theorem start (h : At n textpc%L.concatenate_12 s m)
    (pair : Pair a n s m.data x y) (fit : x.length + y.length ≤ 255)
    (val : s.get .X0 = .ofNat 64 (x.length+y.length)) (gas : Nat) :
    ∃ t u, Frame s t [.X19] ∧ At n textpc%L.copyOperand t u ∧ Kept a m.data u.data ∧
      Registers t (s.get .X17) (s.get .X16) x y.length ∧
      Fill u.data (s.get .X17) (s.get .X16) x y y.length ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have small := pair.left.slot
  have pos := address_eq small
  have lo : Temps.start a ≤ (address (s.get .X17)).toNat := by
    have := pair.first;unfold Temps.start;omega
  have addr : s.get .X19 + BitVec.ofInt 64 (0 : Int64).toInt = address (s.get .X17) := by
    rw [pair.dest];simp
  have byte : CPU.byte (s.get .X0) = (x.length+y.length).toUInt8 := by
    rw [val,←fromByte (by omega : x.length+y.length < 256),byte_widen]
  have act := Temps.storeByte (pc := textpc%L.concatenate_12) (h.rep.state.data.pc s.pc)
    addr byte ⟨_,pair.left.length⟩
  obtain ⟨next,kept,first⟩ := h.save lo (by omega) act (gas+1)
  have fill := Fill.start pair.left pair.right pair.apart (by omega)
  obtain ⟨u,last,k,second⟩ := next.step (textstep%L.concatenate_16 s) gas
  refine ⟨_,u,Frame.refl.put (by decide),last,kept.trans (.upper k),?_,fill.keep k,first.trans second⟩
  constructor <;> simp [get_put,pair.dest,pair.src,pair.len,pair.size,cell]

end GWBasic.Proofs.Text.Expression.Binary.Strings
