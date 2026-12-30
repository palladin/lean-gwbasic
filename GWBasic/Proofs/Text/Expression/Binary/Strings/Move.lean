import GWBasic.Proofs.Text.Expression.Binary.Strings.Fill

/-! The copy loop keeps both slot addresses in registers and decreases the remaining byte count in X22. -/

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


theorem keepCell (read : HasByte d (cell p i) b) (small : p.toNat < 256)
    (bound : i < 256) (upper : CPU.PreservesUpper d e) : HasByte e (cell p i) b := by
  have pos := cell_pos small bound
  unfold HasByte
  rw [upper.memory _ _ (by omega) (by omega)]
  exact read

theorem Fill.keep (h : Fill d p q x y i) (upper : CPU.PreservesUpper d e) : Fill e p q x y i := by
  have small := h.layout.small
  have right := h.layout.right
  have fit := h.layout.short
  refine ⟨h.layout,h.remaining,?_,?_,?_,?_⟩
  · have := address_eq small
    unfold HasByte;rw [upper.memory _ _ (by omega) (by omega)];exact h.len
  · intro j hj
    apply keepCell (h.before j hj) small _ upper
    rw [length_chars] at hj;omega
  · intro j hj ge
    apply keepCell (h.after j hj ge) small _ upper
    rw [length_chars] at hj;omega
  · intro j hj
    apply keepCell (h.src j hj) right _ upper
    rw [length_chars] at hj;omega

structure Registers (s : CPU.State) (p q : Word) (x : String) (i : Nat) : Prop where
  dest : s.get .X19 = cell p x.length
  src : s.get .X20 = address q
  count : s.get .X22 = .ofNat 64 i

theorem indexedLoad {r base off : XReg} (h : At n pc s m) (addr : s.get base + s.get off = p)
    (read : HasByte m.data p b) (gas : Nat)
    (ins : opcode pc = ⟨.W32,.LDRB r (Temps.indexed base off)⟩ := by rfl)
    (ok : AArch64.ordinary r := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put r (CPU.widen b)) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  apply h.assign _ gas ok bound valid (by rw [ins];exact nofun)
  rw [ins]
  exact Temps.loadIndexed (h.rep.state.data.pc s.pc) r base off addr read

theorem store (h : At n textpc%L.copyOperand_8 s m) (regs : Registers s p q x (i+1))
    (fill : Fill m.data p q x y (i+1)) (bound : i < (Variables.chars y).length)
    (val : CPU.byte (s.get .X0) = (Variables.chars y)[i]) (gas : Nat) :
    ∃ u, At n textpc%L.copyOperand_12 s u ∧ Kept p.toNat m.data u.data ∧ Fill u.data p q x y i ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have small := fill.layout.small
  have limit : x.length+(i+1) < 256 := by have := fill.layout.short;have := fill.remaining;omega
  have pos := cell_pos small limit
  let addr := cell p (x.length+(i+1))
  have hi : addr.toNat < 139264 := by unfold addr;omega
  have lo : Temps.start p.toNat ≤ addr.toNat := by unfold addr Temps.start;omega
  have mapped := h.area.mapped addr (by unfold Temps.start at lo;omega) hi
  have ptr : s.get .X19 + s.get .X22 = addr := by
    rw [regs.dest,regs.count]
    simp only [addr,cell,BitVec.ofNat_add,BitVec.add_assoc]
  have act := Temps.storeIndexed (pc := textpc%L.copyOperand_8) (h.rep.state.data.pc s.pc)
    .X0 .X19 .X22 ptr val mapped
  obtain ⟨after,kept,eq⟩ := h.save lo hi act gas
  exact ⟨_,after,kept,fill.step bound,eq⟩

end GWBasic.Proofs.Text.Expression.Binary.Strings
