import GWBasic.Proofs.Text.Expression.Symbols.Heap.Pack

/-! Verify the STRH and STRB instructions used to write the record header. -/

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

variable {ctx : Context st dst ret}

variable {dims : List Nat} {ans : Option Nat}

open Spec.Action (resolve allocate)
variable {done : Action.Done (Binding × Nat)}

open Interactive.Entry (Writes get_write byte_widen)


theorem rawStore16 (rep : CPU.DataRep s d) (pos : s.get .X27 = .ofNat 64 p)
    (reg : XReg) (value : s.get reg = .ofNat 64 i) (limit : i < 65536)
    (fit : p+off+2 ≤ 65536) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W32,.STRH reg (CPU.cell (.ofNat off))⟩ =
      .ok ⟨store d (p+off) (littleEndian i 2),pc+4⟩ := by
  have one := single rep (i:=p+off) (by omega) rfl
  have two := single rep (i:=p+off+1) (by omega) rfl
  rw [BitVec.ofNat_add] at two
  have both := join one two
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc,pc+4⟩ (fun _ =>
    d.store (BitVec.ofInt 64 (((CPU.val d .X27).take 64).signed + (Int64.ofNat off).toInt))
      (w := .W16) (((CPU.val d reg).take 32).take 16) (fun u => .done ⟨u,pc+4⟩))) = _
  rw [Kraken.Effects.run,effective rep pos (by omega),rep.values,value]
  unfold Kraken.AArch64.MachineData.store Kraken.AArch64.MachineData.storeBytes
    Kraken.Effects.storeBytes Kraken.require_access
  rw [show Kraken.AArch64.MemWidth.W16.bytes = 2 from rfl,encode limit]
  erw [both]
  dsimp only
  split <;> rfl

theorem store16 (h : At n pc s m) (pos : s.get .X27 = .ofNat 64 p) (reg : XReg) (off : Nat)
    (fit : p+off+2 ≤ 65536) (value : s.get reg = .ofNat 64 i) (limit : i < 65536)
    (gas : Nat) (ins : opcode pc = ⟨.W32,.STRH reg (CPU.cell (.ofNat off))⟩ := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ t u, Writes s t (p+off) (littleEndian i 2) [] ∧ At n (pc+4) t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := (s.write (.ofNat 64 (p+off)) i.toUInt8).write (.ofNat 64 (p+off+1)) (i >>> 8).toUInt8
  have writes : Writes s t (p+off) (littleEndian i 2) [] := ⟨rfl,fun _ _ => rfl⟩
  have rep : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have run := rawStore16 (pc:=pc) rep pos reg value limit fit
  rw [←ins] at run
  have updated := data rep writes fit ⟨rfl,rfl,rfl⟩
  have kept := upper (bs:=littleEndian i 2) (p:=p+off) m.data fit
  exact ⟨t,_,writes,⟨Zero.represents h.rep updated rfl valid,h.area.upper kept⟩,kept,
    Zero.internal gas h.rep run bound (by rw [ins];exact nofun)⟩

theorem store8 (h : At n pc s m) (pos : s.get .X27 = .ofNat 64 p) (reg : XReg) (off : Nat)
    (fit : p+off < 65536) (value : CPU.byte (s.get reg) = b)
    (gas : Nat) (ins : opcode pc = ⟨.W32,.STRB reg (CPU.cell (.ofNat off))⟩ := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.write (.ofNat 64 (p+off)) b) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have rep : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have run : Machine.cpu ImageIndex.code.labels ⟨m.data,pc⟩ (opcode pc) =
      .ok ⟨store m.data (p+off) [b],pc+4⟩ := by
    rw [ins]
    apply Temps.storeByte (base:=.X27) (off:=Int64.ofNat off) rep _ value ⟨_,single rep fit rfl⟩
    rw [pos,BitVec.ofNat_add]
    change _ + BitVec.ofInt 64 (BitVec.ofNat 64 off).toInt = _
    rw [BitVec.ofInt_toInt]
  have updated := data rep (p:=p+off) (Writes.byte b) fit ⟨rfl,rfl,rfl⟩
  have kept := upper (bs:=[b]) (p:=p+off) m.data fit
  exact ⟨_,⟨Zero.represents h.rep updated rfl valid,h.area.upper kept⟩,kept,
    Zero.internal gas h.rep run bound (by rw [ins];exact nofun)⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
