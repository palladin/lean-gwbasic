import GWBasic.Proofs.Text.Expression.Symbols.Heap.Half

/-! Physical LDRB and LDRH at the current record pointer. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (contains occupied entries entry chars view)
open ImageIndex (opcode codeSize)
variable {row : Binding} {older rows : List Binding} {x y : Word} {ptr off : Nat}


theorem effective (data : CPU.DataRep s d) (pos : s.get .X27 = .ofNat 64 p) (lo : off < 2^63) :
    BitVec.ofInt 64 (((CPU.val d .X27).take 64).signed + (Int64.ofNat off).toInt) =
      .ofNat 64 (p+off) := by
  rw [BitVec.signed,BitVec.ofInt_add,BitVec.ofInt_toInt]
  have ok : (Int64.ofNat off).toInt = off := by
    change (BitVec.ofNat 64 off).toInt = _
    rw [← BitVec.ofInt_natCast,BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  simp [BitVec.take,CPU.val,data.vars,pos,ok,BitVec.ofNat_add]

private theorem extend (v : UInt8) :
    ((BitVec.ofBytes 8 [v]).zeroExtend 32).zeroExtend 64 = CPU.widen v := by
  revert v
  decide +kernel

theorem raw8 (data : CPU.DataRep s d) (pos : s.get .X27 = .ofNat 64 p)
    (reg : XReg) (small : off < 2^63)
    (valid : Mem.loadBytes d.dmem (.ofNat 64 (p+off)) 1 = some [b]) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W32,.LDRB reg (CPU.cell (.ofNat off))⟩ =
      .ok ⟨CPU.assign d reg (CPU.widen b),pc+4⟩ := by
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc, pc+4⟩ (fun _ =>
    d.load (BitVec.ofInt 64 (((CPU.val d .X27).take 64).signed + (Int64.ofNat off).toInt)) .W8
      (fun x u => .done ⟨CPU.assign u reg ((x.zeroExtend 32).zeroExtend 64),pc+4⟩))) = _
  rw [Kraken.Effects.run,effective data pos small]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [valid]
  dsimp only
  split <;> rw [extend] <;> rfl

theorem load8 (h : At n pc s m) (pos : s.get .X27 = .ofNat 64 p) (reg : XReg) (off : Nat)
    (fit : p+off+1 ≤ 65536) (value : s.read (.ofNat 64 (p+off)) = b)
    (gas : Nat) (ins : opcode pc = ⟨.W32,.LDRB reg (CPU.cell (.ofNat off))⟩ := by rfl)
    (ok : AArch64.ordinary reg := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put reg (CPU.widen b)) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data := h.rep.state.data.pc s.pc
  have run := raw8 (pc:=pc) (off:=off) data pos reg (by omega) (single data (by omega) value)
  rw [←ins] at run
  exact h.assign run gas ok bound valid (by rw [ins];exact nofun)

theorem raw16 (data : CPU.DataRep s d) (pos : s.get .X27 = .ofNat 64 p)
    (reg : XReg) (small : off < 2^63) (limit : i < 65536)
    (valid : Mem.loadBytes d.dmem (.ofNat 64 (p+off)) 2 = some (littleEndian i 2)) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W32,.LDRH reg (CPU.cell (.ofNat off))⟩ =
      .ok ⟨CPU.assign d reg (.ofNat 64 i),pc+4⟩ := by
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc, pc+4⟩ (fun _ =>
    d.load (BitVec.ofInt 64 (((CPU.val d .X27).take 64).signed + (Int64.ofNat off).toInt)) .W16
      (fun x u => .done ⟨CPU.assign u reg ((x.zeroExtend 32).zeroExtend 64),pc+4⟩))) = _
  rw [Kraken.Effects.run,effective data pos small]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [valid]
  dsimp only
  split <;> rw [decode limit] <;> rfl

theorem load16 (h : At n pc s m) (pos : s.get .X27 = .ofNat 64 p) (reg : XReg) (off : Nat)
    (fit : p+off+2 ≤ 65536) (limit : i < 65536) (buf : bytesAt s (p+off) (littleEndian i 2))
    (gas : Nat) (ins : opcode pc = ⟨.W32,.LDRH reg (CPU.cell (.ofNat off))⟩ := by rfl)
    (ok : AArch64.ordinary reg := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put reg (.ofNat 64 i)) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data := h.rep.state.data.pc s.pc
  have run := raw16 (pc:=pc) (off:=off) data pos reg (by omega) limit (pair data fit buf)
  rw [←ins] at run
  exact h.assign run gas ok bound valid (by rw [ins];exact nofun)

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
