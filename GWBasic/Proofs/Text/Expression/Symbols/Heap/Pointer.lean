import GWBasic.Proofs.Text.Expression.Symbols.Heap.Load

/-! Enter a record at the physical address held in X19. All valid links fit in the low workspace. -/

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


open Machine (reg)

def addRecord : Kraken.AArch64.Instr :=
  ⟨.W64,.ADD_s (reg .X27) (reg .X25) ⟨reg .X19,0,.LSL⟩⟩

theorem point (h : At n pc s m) (pos : s.get .X19 = .ofNat 64 p) (lt : p < 65536)
    (gas : Nat) (ins : opcode pc = addRecord := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put .X27 (.ofNat 64 p)) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let value := BitVec.ofNat 64 p
  let u : MachineState := ⟨CPU.assign m.data .X27 value,pc+4⟩
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have action : Machine.cpu ImageIndex.code.labels ⟨m.data,pc⟩ (opcode pc) = .ok u := by
    rw [ins]
    change @Except.ok String MachineState ⟨CPU.assign m.data .X27 ((CPU.val m.data .X25).take 64 +
      ((CPU.val m.data .X19).take 64 <<< (0 : Nat))),pc+4⟩ = _
    have zero : s.get .X25 = 0 := h.rep.safe.base
    simp [BitVec.take,data.values,zero,pos,u,value]
  have safe := (h.rep.safe.atPC (p:=pc+4) (by rw [ImageIndex.size];exact valid)).addr value
  rw [show mask value = value from small_mask lt] at safe
  have kept : CPU.PreservesUpper m.data u.data := .assign _ _ _ (by decide)
  exact ⟨u,⟨⟨⟨rfl,(data.put .X27 value).pc _⟩,safe⟩,h.area.upper kept⟩,kept,
    Zero.internal gas h.rep action bound (by rw [ins];exact nofun)⟩

set_option maxHeartbeats 1500000 in
theorem loadHead (base : d.regs.X26 = 65536) (h : HasWord d 65952 a) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.selectName_12⟩ (opcode textpc%L.selectName_12) =
      .ok ⟨CPU.assign d .X19 (.ofNat 64 a),textpc%L.matchSymbol⟩ := by
  change Kraken.Effects.run 0 (d.load (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 416))
    .W64 (fun x u => .done ⟨CPU.assign u .X19 x,textpc%L.matchSymbol⟩)) = _
  rw [base]
  exact Calls.load h (fun x u => .done ⟨CPU.assign u .X19 x,textpc%L.matchSymbol⟩)

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
