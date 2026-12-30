import GWBasic.Proofs.Text.Assignment.Source
import GWBasic.Proofs.Text.Assignment.Save
import GWBasic.Proofs.Text.Evaluation.Check

/-! An assignment validates the equals sign, runs the shared evaluator, and checks its entire remaining input before writing. -/

namespace GWBasic.Proofs.Text.Assignment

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

open Evaluation
open Spec (Symbol Binding)
open Spec.Action (allocate)
variable {sym : Symbol} {ix steps : List Nat} {tail : Code} {i : Nat}

open Expression.Symbols
open Spec (NumericType Value)
variable {other : Spec.Environment} {row : Binding} {older newer rows : List Binding}
  {j pos : Nat} {ty : NumericType} {letter : Fin 26} {value : Value}

open Entry (Writes)
open Entry.Flow.Assignment (name regs)
variable {x : String} {done : Action.Done Spec.Workspace}

open Calls (frame Space Slot SavedSlots)
open ImageIndex (opcode)
variable {prior : Spec.Environment} {before : CPU.State} {prev : MachineData}


verify_text L.storeNamed_8 .. L.storeNamed_12

theorem right (h : Top w env shadow r loc lines last dst {} n xs textpc%L.storeNamed_8 s m)
    (place : Place env sym ix pos) (addr : s.get .X19 = .ofNat 64 pos) (width : s.get .X15 = tag sym.kind)
    (enough : budget {} xs+1300 ≤ gas) :
    Matches (Related P) (rhs w loc lines (rest xs) sym ix (args xs) env (env.state w pending))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨a,b,fr,ha,ea⟩ := (focus h).require 61 textpc%L.storeNamed_16
    (textstep%L.storeNamed_8 _) (fun a => textstep%L.storeNamed_12 a) j
  rw [ea]
  by_cases eq : head xs = 61
  · rw [ite_eq_left eq] at ha
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char '=' :: ts := Control.Path.symbol h.input.toTail.toTokens eq
    obtain ⟨input,used,hi⟩ := h.input.punct (by decide)
    have top := ha.top ((fr.reg _ (by decide)).trans h.stack.top)
    have price : budget {} (spaces ts)+skipCost ts+69 ≤ j := by
      have := skipNext h.input.toTail
      have := used.shorter
      have := used.bytes
      unfold budget at *
      omega
    obtain ⟨g,rfl⟩ := splitGas j (7+skipCost ts+2)
    obtain ⟨t,u,last,init,run⟩ := save top (pos:=pos) (sym:=sym) ((fr.reg _ (by decide)).trans addr)
      ((fr.reg _ (by decide)).trans width) g
    rw [show g+(7+skipCost ts+2) = g+7+skipCost ts+2 by omega,run,hi,rhs]
    apply evaluate last init rfl pending _ (trimmed h.input.toTail.toTokens.tail).symm
      (by change budget {} (spaces ts) + 60 ≤ g;omega)
    intro e ys count q z v remaining consumed ready val pay
    rw [←used.next,←consumed.next]
    exact delivered ready place val (by unfold budget at pay;omega)
  · rw [ite_eq_right eq] at ha
    have no : ¬∃ ts, args xs = .char '=' :: ts := mt (h.input.toTail.toTokens.begins 61).mpr eq
    rw [rhs]
    · exact ha.active.syntaxError Control.Repair.correction pending (by unfold budget at enough;omega)
    · exact fun ts eq => no ⟨ts,eq⟩

end GWBasic.Proofs.Text.Assignment
