import GWBasic.Proofs.Text.Evaluation.Atom
import GWBasic.Proofs.Text.Control.Completion

/-! DEF SEG stores zero for the default segment and segment plus one for an explicit assignment. -/

namespace GWBasic.Proofs.Text.Segment

open Evaluation

open Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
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

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}

variable {seg : Option Nat} {e : MachineData}
open ImageIndex (opcode)


def site (seg : Option Nat) : Int64 := if seg.isSome then textpc%L.readSegment_16 else textpc%L.defCommand_24
def next (seg : Option Nat) : Int64 := if seg.isSome then textpc%L.readSegment_20 else textpc%L.defCommand_28
abbrev value (seg : Option Nat) : Word := .ofNat 64 (seg.elim 0 Nat.succ)
def write (d : MachineData) (seg : Option Nat) := High.write d 65976 (value seg)

theorem store (base : d.regs.X26 = 65536) (slot : Zero.Mapped d 65976)
    (arg : seg.isSome → CPU.val d .X17 = value seg) :
    Machine.cpu ImageIndex.code.labels ⟨d,site seg⟩ (opcode (site seg)) =
      .ok ⟨write d seg,next seg⟩ := by
  cases seg with
  | none =>
    change Kraken.Effects.run 0 (d.store (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 440))
      (w:=.W64) (0 : Word) (fun u => .done ⟨u,textpc%L.defCommand_28⟩)) = _
    rw [base]
    exact High.store (value:=0) slot (fun u => .done ⟨u,textpc%L.defCommand_28⟩)
  | some i =>
    simp only [site,next,Option.isSome_some,ite_true]
    change Kraken.Effects.run 0 (d.store (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 440))
      (w:=.W64) ((CPU.val d .X17).take 64) (fun u => .done ⟨u,textpc%L.readSegment_20⟩)) = _
    rw [base,arg rfl]
    simp only [BitVec.take,BitVec.extractLsb'_eq_self]
    exact High.store (value:=value (some i)) slot (fun u => .done ⟨u,textpc%L.readSegment_20⟩)

theorem saved (h : Text.Saved w env shadow s m) (bound : seg.getD 4096 < 65536) :
    Text.Saved w {env with segment:=seg} shadow s ⟨write m.data seg,next seg⟩ := by
  have stable : Stable m.data (write m.data seg) := by
    intro x n range
    exact High.other _ _ _ (by decide) (by have := range.2.1;omega) (Or.symm range.2.2.2.2)
  have old := h.persistent.keep stable (by
    unfold Zero.Mapped write
    rw [High.other _ _ _ (by decide) (by decide) (by decide)]
    exact h.persistent.scratch)
  exact ⟨h.table,h.cells,h.fits,⟨old.scratch,old.mapped,old.guest,old.width,old.bar⟩,
    ⟨(High.other _ _ _ (by decide) (by decide) (by decide)).trans h.variables.head,
      High.read ..,h.variables.types,h.variables.bindings,bound,h.variables.unique⟩⟩

theorem update (h : Active w env shadow loc lines (site seg) s m)
    (arg : seg.isSome → s.get .X17 = value seg) (bound : seg.getD 4096 < 65536) (gas : Nat) :
    ∃ b, Active w {env with segment:=seg} shadow loc lines (next seg) s b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have rep := h.here.rep
  have data : CPU.DataRep s (write m.data seg) := High.data (rep.state.data.pc s.pc) _ (by decide) (by decide)
  have step := store (seg:=seg) h.here.base ⟨_,h.saved.variables.segment⟩
    (fun present => (rep.state.data.vars .X17).trans (arg present))
  have after := Zero.represents (dst:=next seg) rep data rfl (by cases seg <;> simp only [next,Option.isSome] <;> decide +kernel)
  refine ⟨_,⟨⟨saved h.saved bound,h.stored,h.limit,after,h.here.base,h.here.stack,?_,
    fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩,h.origin,h.column,h.frames⟩,?_⟩
  · exact (High.other _ _ _ (by decide) (by decide) (by decide)).trans h.here.slot
  exact Zero.internal gas rep step (by cases seg <;> simp only [site,Option.isSome] <;> decide +kernel) (by cases seg <;> simp only [site,Option.isSome] <;> exact nofun)

end GWBasic.Proofs.Text.Segment
