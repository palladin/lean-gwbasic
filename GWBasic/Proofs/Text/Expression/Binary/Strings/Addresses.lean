import GWBasic.Proofs.Text.Expression.Binary.Apply

/-! The operands use separate slots. Compute both addresses without changing the saved indices. -/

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


verify_text L.stringLeft_12 .. L.stringLeft_16

theorem base (h : d.regs.X26 = 65536) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.stringLeft_8⟩ (opcode textpc%L.stringLeft_8) =
      .ok ⟨CPU.assign d .X0 73728,textpc%L.stringLeft_12⟩ := by
  change @Except.ok String MachineState
    ⟨CPU.assign d .X0 (d.regs.X26.toBitVec.take 64 + 8192),textpc%L.stringLeft_12⟩ = _
  rw [h]
  rfl

theorem addresses (h : At n textpc%L.stringLeft_8 s m) (gas : Nat) :
    ∃ t u, Frame s t [.X0,.X19,.X20] ∧ At n textpc%L.stringLeft_20 t u ∧
      t.get .X19 = address (s.get .X17) ∧ t.get .X20 = address (s.get .X16) ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,kb,x⟩ := h.assign (base h.area.base) (gas+2)
  let a := s.put .X0 73728
  let c := a.put .X19 (a.get .X0 + (a.get .X17 <<< 8))
  let t := c.put .X20 (c.get .X0 + (c.get .X16 <<< 8))
  have run := (silent (gas := 1) (textstep%L.stringLeft_12 a)).trans
    (silent (gas := 0) (textstep%L.stringLeft_16 c))
  obtain ⟨u,last,k,y⟩ := hb.path run gas
  refine ⟨t,u,?_,last,?_,?_,kb.trans k,x.trans y⟩
  · unfold t c a;keep_registers
  all_goals simp [t,c,a,address,get_put]

theorem load {r base : XReg} (h : At n pc s m) (addr : s.get base = p)
    (byte : HasByte m.data p b) (gas : Nat)
    (ins : opcode pc = ⟨.W32,.LDRB r (Block.atReg base)⟩ := by rfl)
    (ok : AArch64.ordinary r := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put r (CPU.widen b)) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have pos : CPU.val m.data base = p := (h.rep.state.data.vars base).trans addr
  apply h.assign _ gas ok bound valid (by rw [ins];exact nofun)
  rw [ins]
  apply Block.byteLoad
  rw [pos];exact byte

end GWBasic.Proofs.Text.Expression.Binary.Strings
