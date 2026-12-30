import GWBasic.Proofs.Text.Expression.Calls.Argument

/-! Check a required punctuation byte and consume it together with any following spaces. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor)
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

namespace Calls
open Interactive.Entry (Scratch get_write)
variable {next : Int64} {rs : List XReg}


open Interactive.Entry (compared compared_eq)
open Temps (skipCost)

theorem check (h : Top w env shadow r loc lines last dst st n xs pc s m) (b : UInt8) (next : Int64)
    (cmp : Block.atInstruction pc s = .ok (.internal,located (pc+4) (compared s .X1 (CPU.widen b))))
    (jne : ∀ a, Block.atInstruction (pc+4) a =
      .ok (.internal,located (if !a.equal then textpc%L.syntax else next) a))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (second : pc+4 ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Frame s t [] ∧ CPU.PreservesUpper m.data u.data ∧
      Top w env shadow r loc lines last dst st n xs (if head xs = b then next else textpc%L.syntax) t u ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := compared s .X1 (CPU.widen b)
  obtain ⟨a,ha,ka,x⟩ := h.machine.step cmp (gas+1) plain
  obtain ⟨u,hu,ku,y⟩ := ha.step (jne t) gas second
  have eq : (!t.equal) = true ↔ head xs ≠ b := by
    simp only [t,compared_eq,h.cursor.head,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr Interactive.Entry.Scan.byte_eq
  simp only [eq,ite_not] at hu
  have fr : Frame s t [] := Frame.refl.cmp
  exact ⟨t,u,fr,ka.trans ku,h.move fr hu (ka.trans ku),x.trans y⟩

theorem advance (h : Top w env shadow r loc lines last dst st n (.char c :: xs) pc s m)
    (valid : Screen.punctuation c)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar
      (s.put .X30 next.toUInt64.toBitVec))) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Frame s t Control.Path.nextRegs ∧ CPU.PreservesUpper m.data u.data ∧
      Top w env shadow r loc lines last dst st n (spaces xs) next t u ∧
      Console.cycle .terminal (gas+skipCost xs) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  obtain ⟨input,used,_⟩ := h.input.punct valid
  have cur : Cursor last (c.toNat.toUInt8::packed xs) s := h.cursor
  obtain ⟨t,u,fr,last',look,upper,eq⟩ := h.machine.next h.input.toTail.toTokens.tail cur bl gas plain
  have := h.capacity
  have := used.shorter
  exact ⟨t,u,fr,upper,h.advance fr last' (.upper upper) input look (by omega),eq⟩

theorem price (st : Stack) (h : Input r (.char c :: xs)) (used : Consumed (.char c :: xs) (spaces xs)) :
    budget st (spaces xs) + skipCost xs + 499998 ≤ budget st (.char c :: xs) := by
  have := used.shorter
  have := h.toTail.toTokens.tail.length
  unfold budget skipCost
  rw [show size (.char c::xs) = size xs + 1 from rfl];omega

end GWBasic.Proofs.Text.Expression.Calls
