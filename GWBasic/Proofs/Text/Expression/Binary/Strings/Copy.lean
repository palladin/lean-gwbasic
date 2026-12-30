import GWBasic.Proofs.Text.Expression.Binary.Strings.Move

/-! Each iteration of copyOperand copies one byte, including embedded zero bytes. The counter alone controls termination. -/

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


verify_text L.copyOperand_12 .. L.copyOperand_16

abbrev changes : List XReg := [.X0,.X22]

theorem one (h : At n textpc%L.copyOperand s m) (regs : Registers s p q x (i+1))
    (fill : Fill m.data p q x y (i+1)) (gas : Nat) :
    ∃ t u, Frame s t changes ∧ At n textpc%L.copyOperand t u ∧ Kept p.toNat m.data u.data ∧
      Registers t p q x i ∧ Fill u.data p q x y i ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have fit := fill.layout.short
  have le := fill.remaining
  have size : i < (Variables.chars y).length := by rw [length_chars];omega
  obtain ⟨b,hb,kb,fst⟩ := h.branch false .X22 "atomReady" textpc%L.atomReady (gas+4)
  have nonzero : ¬Control.ZeroBranch.take false (s.get .X22) = true := by
    have ne : BitVec.ofNat 64 (i+1) ≠ 0 := by
      intro eq
      have z := congrArg BitVec.toNat eq
      change (i+1) % 2^64 = 0 at z
      omega
    simpa [Control.ZeroBranch.take,regs.count] using ne
  rw [ite_eq_right nonzero] at hb
  have ptr : s.get .X20 + s.get .X22 = cell q (i+1) := by rw [regs.src,regs.count];rfl
  obtain ⟨c,hc,kc,snd⟩ := indexedLoad (r := .X0) hb ptr ((fill.keep kb).src i size) (gas+3)
  let a := s.put .X0 (CPU.widen (Variables.chars y)[i])
  have reg : Registers a p q x (i+1) := by
    constructor <;> simp [a,get_put,regs.dest,regs.src,regs.count]
  have val : CPU.byte (a.get .X0) = (Variables.chars y)[i] := by simp [a,get_put,byte_widen]
  have upper := kb.trans kc
  obtain ⟨v,hv,kv,copy,third⟩ := store hc reg (fill.keep upper) size val (gas+2)
  let t := a.put .X22 (a.get .X22 - 1)
  have path := (silent (gas := 1) (textstep%L.copyOperand_12 a)).trans
    (silent (gas := 0) (textstep%L.copyOperand_16 t))
  obtain ⟨u,last,ku,fourth⟩ := hv.path path gas
  refine ⟨t,u,?_,last,(Kept.upper upper).trans (kv.trans (.upper ku)),?_,copy.keep ku,
    ((fst.trans snd).trans third).trans fourth⟩
  · unfold t a;keep_registers
  · constructor
    · simp [t,get_put,reg.dest]
    · simp [t,get_put,reg.src]
    · rw [show t = a.put .X22 (a.get .X22 - 1) from rfl,get_put,ite_eq_left rfl,
        reg.count,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _

theorem copy (h : At n textpc%L.copyOperand s m) (regs : Registers s p q x i)
    (fill : Fill m.data p q x y i) (gas : Nat) :
    ∃ t u, Frame s t changes ∧ At n textpc%L.atomReady t u ∧ Kept p.toNat m.data u.data ∧
      StringAt u.data p (x++y) ∧
      Console.cycle .terminal (gas+1+5*i) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  induction i generalizing s m with
  | zero =>
    obtain ⟨u,last,kept,eq⟩ := h.branch false .X22 "atomReady" textpc%L.atomReady gas
    rw [regs.count,ite_eq_left (by decide)] at last
    exact ⟨s,u,.refl,last,.upper kept,fill.finish.keep kept,eq⟩
  | succ i ih =>
    obtain ⟨c,b,fc,hb,kb,reg,after,x⟩ := one h regs fill (gas+1+5*i)
    obtain ⟨t,u,ft,last,kt,out,y⟩ := ih hb reg after
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ⟨t,u,fc.trans ft,last,kb.trans kt,out,x.trans y⟩

end GWBasic.Proofs.Text.Expression.Binary.Strings
