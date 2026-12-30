import GWBasic.Proofs.Text.Expression.Symbols.Heap.Store

/-! Two indexed byte stores implement the name copy and the zero-fill loop. -/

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


theorem indexed (h : At n pc s m) {base reg off : XReg}
    (addr : s.get base + s.get off = .ofNat 64 i) (fit : i < 65536) (value : CPU.byte (s.get reg) = b)
    (gas : Nat) (ins : opcode pc = ⟨.W32,.STRB reg (Temps.indexed base off)⟩ := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.write (.ofNat 64 i) b) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have rep : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have run := Temps.storeIndexed (pc:=pc) rep reg base off addr value ⟨_,single rep fit rfl⟩
  rw [←ins] at run
  have updated := data rep (p:=i) (Writes.byte b) fit ⟨rfl,rfl,rfl⟩
  have kept := upper (bs:=[b]) (p:=i) m.data fit
  exact ⟨_,⟨Zero.represents h.rep updated rfl valid,h.area.upper kept⟩,kept,
    Zero.internal gas h.rep run bound (by rw [ins];exact nofun)⟩

theorem clear (h : At n textpc%L.zeroCell_4 s m)
    (addr : s.get .X27 + s.get .X16 = .ofNat 64 i) (fit : i < 65536) (gas : Nat) :
    ∃ u, At n textpc%L.zeroCell_8 (s.write (.ofNat 64 i) 0) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have rep : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have run := Temps.storeZero (pc:=textpc%L.zeroCell_4) rep .X27 .X16 addr ⟨_,single rep fit rfl⟩
  have updated := data rep (p:=i) (Writes.byte 0) fit ⟨rfl,rfl,rfl⟩
  have kept := upper (bs:=[0]) (p:=i) m.data fit
  exact ⟨_,⟨Zero.represents (dst:=textpc%L.zeroCell_8) h.rep updated rfl,h.area.upper kept⟩,kept,
    Zero.internal gas h.rep run⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
