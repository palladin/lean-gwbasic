import GWBasic.Proofs.Text.Expression.Retained
import GWBasic.Proofs.Text.Control.NextChar

/-! Skipping source bytes inside the expression evaluator, including
a nested argument where the physical SP lies below the prompt SP. -/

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

namespace Temps

open High (Mapped HasByte writeByte)
open ImageIndex (opcode)

variable {e f : MachineData} {i p q : Word} {n a : Nat} {b : UInt8}

open Interactive.Entry (leading afterSpaces compared compared_eq)
open Control.Path (nextRegs exec more)
open ImageIndex (pollPC)

theorem At.path {cost : Nat} (h : At n pc s m)
    (path : exec cost pc s = exec 0 dst t) (gas : Nat) :
    ∃ b, At n dst t b ∧ CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+cost) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨b,rep,kept,same⟩ := Block.silent h.rep path gas
  exact ⟨b,⟨rep,h.area.upper kept⟩,kept,same⟩

def skipCost (xs : Code) := 7 + leading (packed xs)*5

theorem At.next (h : At n pc s m) (valid : Tokens xs) (cur : Cursor last (b::packed xs) s)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (ordinary : pc ≠ pollPC := by decide +kernel) :
    ∃ t u, Frame s t nextRegs ∧ At n dst t u ∧ Cursor last (packed (spaces xs)) t ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+skipCost xs) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  have fr : Frame s a [.X30] := Frame.refl.put (by decide)
  have link : CPU.returnPC a .X30 = dst := by unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl]
  obtain ⟨t,keep,last,run⟩ := Control.Path.nextChar (Control.Reference.keep cur fr) 0
  rw [link] at run
  rw [valid.bytes] at last
  have all : Frame s t nextRegs := (fr.weaken (by decide)).trans (keep.weaken (by decide))
  have path := (more (gas := 0+5+leading (packed xs)*5+1) bl
    (by simp [Control.Path.region,ordinary])).trans run
  obtain ⟨u,after,k,same⟩ := h.path path gas
  rw [show 0+5+leading (packed xs)*5+1+1 = skipCost xs by unfold skipCost;omega] at same
  exact ⟨t,u,all,after,last,k,same⟩

theorem At.prefix (h : At n textpc%L.keyFunction s m) (valid : Tokens xs)
    (cur : Cursor last (209::packed xs) s) (gas : Nat) :
    ∃ t u, Frame s t nextRegs ∧ At n (if head (spaces xs) = 36 then textpc%L.keyFunction_12
        else textpc%L.syntax) t u ∧ Cursor last (packed (spaces xs)) t ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2+skipCost xs) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  obtain ⟨t,u,fr,h1,ptr',upper,path⟩ := h.next (dst := textpc%L.keyFunction_4) valid cur
    (textstep%L.keyFunction s) (gas+2)
  let a := compared t .X1 36
  have test : a.equal = true ↔ head (spaces xs) = 36 := by
    unfold a
    rw [compared_eq,beq_iff_eq,ptr'.head]
    exact (by decide +kernel : ∀ b : UInt8, CPU.widen b = 36 ↔ b = 36) _
  obtain ⟨v,h2,k1,x1⟩ := h1.step (textstep%L.keyFunction_4 t) (gas+1)
  obtain ⟨y,h3,k2,x2⟩ := h2.step (textstep%L.keyFunction_8 a) gas
  refine ⟨a,y,fr.cmp,?_,ptr'.keep (Frame.refl (rs := [])).cmp,
    (upper.trans k1).trans k2,path.trans (x1.trans x2)⟩
  by_cases eq : head (spaces xs) = 36
  · rw [ite_eq_left eq]
    simpa only [test.mpr eq,Bool.not_true,Bool.false_eq_true,↓reduceIte] using h3
  · rw [ite_eq_right eq]
    simpa only [Bool.eq_false_iff.mpr (mt test.mp eq),Bool.not_false,↓reduceIte] using h3

end Temps

end GWBasic.Proofs.Text.Expression
