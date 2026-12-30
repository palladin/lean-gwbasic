import GWBasic.Proofs.Text.Expression.Binary.Symbol

/-! The packed string path uses X25 plus an unmasked register.
Both accesses stay inside the 64 KiB workspace. -/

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

namespace Binary

open Spec (Op Relation)
open Spec.Expression (infix? Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)
open Interactive.Entry.Flow (head_cons size_cons)
variable {op : Infix} {zs tail : Code} {x y : Token}

open Interactive.Entry (Writes compared compared_eq get_compared get_write byte_widen)
open Control.Path (exec more nextRegs)
open ImageIndex (opcode codeSize)
variable {i : Nat} {word : Word}


theorem lowAddress (h : At n pc s m) {off : XReg}
    (addr : s.get off = .ofNat 64 i) : s.get .X25 + s.get off = .ofNat 64 i := by
  have zero : s.get .X25 = 0 := h.rep.safe.base
  simp [zero,addr]

theorem lowStore {off reg : XReg} (h : At n pc s m)
    (addr : s.get off = .ofNat 64 i) (fit : i < 65536) (value : CPU.byte (s.get reg) = b)
    (gas : Nat) (ins : opcode pc = ⟨.W32,.STRB reg (Temps.indexed .X25 off)⟩ := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.write (.ofNat 64 i) b) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have mapped := data.mem (.ofNat 64 i) (by rw [BitVec.toNat_ofNat];omega)
  have run := Temps.storeIndexed (pc := pc) data reg .X25 off (lowAddress h addr) value ⟨_,mapped⟩
  have same : High.writeByte m.data (.ofNat 64 i) b = Machine.transfer m.data (.ofNat 64 i) b := by
    unfold Machine.transfer
    rw [small_mask fit];rfl
  rw [←ins,same] at run
  have kept := CPU.PreservesUpper.write m.data (.ofNat 64 i) b
  exact ⟨_,⟨Zero.represents h.rep (data.write _ _) rfl valid,h.area.upper kept⟩,kept,
    Zero.internal gas h.rep run bound (by rw [ins];exact nofun)⟩

theorem lowLoad {off reg : XReg} (h : At n pc s m)
    (addr : s.get off = .ofNat 64 i) (fit : i < 65536) (value : s.read (.ofNat 64 i) = b)
    (gas : Nat) (ins : opcode pc = ⟨.W32,.LDRB reg (Temps.indexed .X25 off)⟩ := by rfl)
    (ok : AArch64.ordinary reg := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put reg (CPU.widen b)) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have mapped := data.mem (.ofNat 64 i) (by rw [BitVec.toNat_ofNat];omega)
  rw [CPU.State.read,small_mask fit] at value
  rw [value] at mapped
  have run := Temps.loadIndexed (pc := pc) data reg .X25 off (lowAddress h addr) mapped
  rw [←ins] at run
  exact h.assign run gas ok bound valid (by rw [ins];exact nofun)

end Binary

end GWBasic.Proofs.Text.Expression
