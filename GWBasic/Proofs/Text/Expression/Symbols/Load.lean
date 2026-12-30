import GWBasic.Proofs.Text.Expression.Symbols.Save
import GWBasic.Proofs.Text.Expression.Indexed

/-! Load a byte from the default type table or one of the two names being compared. -/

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


open ImageIndex (opcode codeSize)

theorem lowLoad {base off reg : XReg} (h : At n pc s m)
    (addr : s.get base + s.get off = .ofNat 64 i) (fit : i < 65536) (value : s.read (.ofNat 64 i) = b)
    (gas : Nat) (ins : opcode pc = ⟨.W32,.LDRB reg (Temps.indexed base off)⟩ := by rfl)
    (ok : AArch64.ordinary reg := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put reg (CPU.widen b)) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have mapped := data.mem (.ofNat 64 i) (by rw [BitVec.toNat_ofNat];omega)
  rw [CPU.State.read,small_mask fit] at value
  rw [value] at mapped
  have run := Temps.loadIndexed (pc := pc) data reg base off addr mapped
  rw [←ins] at run
  exact h.assign run gas ok bound valid (by rw [ins];exact nofun)

end GWBasic.Proofs.Text.Expression.Symbols
