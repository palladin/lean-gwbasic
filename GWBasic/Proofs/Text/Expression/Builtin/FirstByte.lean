import GWBasic.Proofs.Text.Expression.Builtin.Integer

/-! Read the first byte of a nonempty string, including a zero byte, after the length test. -/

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

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)
variable {c : Context st dst f} {target : Int64}
variable {done : Action.Done Datum} {x : String} {i : Word}


open ImageIndex (opcode code codeSize)

private theorem extend (v : UInt8) :
    ((BitVec.ofBytes 8 [v]).zeroExtend 32).zeroExtend 64 = CPU.widen v := by
  revert v
  decide +kernel

theorem readFirst {base : XReg} (reg : XReg) (valid : Mem.loadBytes d.dmem (CPU.val d base + 1) 1 = some [b]) :
    Machine.cpu code.labels ⟨d,pc⟩ ⟨.W32,.LDRB reg (Temps.field 1 base)⟩ =
      .ok ⟨CPU.assign d reg (CPU.widen b),pc+4⟩ := by
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc, pc+4⟩ (fun _ =>
    d.load (BitVec.ofInt 64 (((CPU.val d base).take 64).signed + (1 : Int64).toInt)) .W8
      (fun x u => .done ⟨CPU.assign u reg ((x.zeroExtend 32).zeroExtend 64),pc+4⟩))) = _
  rw [Kraken.Effects.run]
  simp only [BitVec.take, BitVec.extractLsb'_eq_self, BitVec.signed,
    BitVec.ofInt_add,BitVec.ofInt_toInt]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [valid]
  dsimp only
  split <;> rw [extend] <;> rfl

theorem firstByte {ch : Char} {cs : List Char}
    (h : Top w env shadow r loc lines last target st n xs pc s m)
    (slot : StringAt m.data i x) (ptr : s.get .X17 = address i) (reg : XReg)
    (list : x.toList = ch :: cs) (gas : Nat)
    (ins : opcode pc = ⟨.W32,.LDRB reg (Temps.field 1 .X17)⟩ := by rfl)
    (ok : AArch64.ordinary reg := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (next : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put reg (CPU.widen ch.toNat.toUInt8)) u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have one := slot.chars 0 (by simp [Variables.chars,list])
  have read : Mem.loadBytes m.data.dmem (CPU.val m.data .X17 + 1) 1 = some [ch.toNat.toUInt8] := by
    have pos : CPU.val m.data .X17 = address i := (h.machine.rep.state.data.vars .X17).trans ptr
    rw [pos]
    simpa [Variables.chars,list] using one
  exact h.machine.assign (by rw [ins];exact readFirst reg read) gas ok bound next (by rw [ins];exact nofun)

theorem nonempty (h : Top w env shadow r loc lines last target st n xs pc s m)
    (slot : StringAt m.data i x) (ptr : s.get .X17 = address i) (gas : Nat)
    (ins : opcode pc = ⟨.W32,.LDRB (Machine.reg .X0) (Block.atReg .X17)⟩ := by rfl)
    (br : opcode (pc+4) = Control.ZeroBranch.instruction false .X0 "illegal" := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (again : index (pc+4) < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel)
    (skip : addressOK codeSize (pc+4+4) := by decide +kernel) :
    ∃ t u, Frame s t [.X0] ∧ Top w env shadow r loc lines last target st n xs
      (if x.toList = [] then textpc%L.illegal else pc+4+4) t u ∧ StringAt u.data i x ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,ha,ka,read⟩ := lengthByte h slot ptr .X0 (gas+1) ins (by decide) bound valid
  obtain ⟨u,last',ku,br'⟩ := ha.branch false .X0 "illegal" textpc%L.illegal gas br
    (by decide +kernel) again (by decide +kernel) skip
  have test : Control.ZeroBranch.take false ((s.put .X0 (CPU.widen x.length.toUInt8)).get .X0) = true ↔
      x.toList = [] := by
    rw [get_put,ite_eq_left rfl,widen _ slot.short]
    simp only [Control.ZeroBranch.take,Bool.false_eq_true,ite_false,beq_iff_eq,
      ←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := slot.short;omega : x.length < 2^64)]
    simp
  simp only [test] at last'
  have fr : Frame s (s.put .X0 (CPU.widen x.length.toUInt8)) [.X0] := Frame.refl.put (by decide)
  exact ⟨_,u,fr,h.move fr last' (ka.trans ku),slot.keep (ka.trans ku),read.trans br'⟩

end Builtin

end GWBasic.Proofs.Text.Expression
