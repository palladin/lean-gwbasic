import GWBasic.Proofs.Text.Dimension.Declare

/-! One or more declarations, including the empty declaration after a trailing comma. -/

namespace GWBasic.Proofs.Text.Dimension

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
variable {target ret : Int64} {ptr : Nat} {ctx : Symbols.Context {} dst ret}
  {done : Action.Done Binding} {zs : Code} {letter : Fin 26} {cs : List Char}


verify_text L.dimension .. L.dimension_24

def Loop (P : Invariant) (steps : List Nat) : Prop :=
  ∀ {w shadow env r loc lines last n xs s m gas pending},
    Focus w env shadow r loc lines last n xs textpc%L.dimension_4 s m →
    (args xs).length ≤ steps.length → budget {} xs+3 ≤ gas →
    Matches (Related P) (run w pending loc lines (rest xs) steps env (args xs))
      (Console.cycle .terminal gas (.running none m))

theorem next (ih : Loop P steps) (len : (args zs).length ≤ steps.length+1) :
    Next P w shadow r loc lines last zs pending steps := by
  intro env ys n s m gas binding used h low
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,_,hf,eq⟩ := h.test 44 textpc%L.dimension textpc%L.dimension_24
    (textstep%L.dimension_16 _) (fun a => textstep%L.dimension_20 a) j
  rw [eq,←used.next]
  by_cases comma : head ys = 44
  · rw [ite_eq_left comma] at hf
    obtain ⟨ts,rfl⟩ : ∃ ts, ys = .char ',' :: ts := Control.Path.symbol hf.input.toTail.toTokens comma
    obtain ⟨input,ate,first⟩ := hf.input.punct (by decide)
    have price := Calls.price {} hf.input ate
    obtain ⟨i,rfl⟩ := splitGas j (skipCost ts)
    obtain ⟨b,d,_,ha,path⟩ := hf.advance input ate (dst:=textpc%L.dimension_4)
      (textstep%L.dimension _) i
    rw [path,first,restOfList,←ate.next,←trimmed h.input.toTail.toTokens.tail]
    exact ih ha (by have := used.shorter;have := ate.shorter;omega) (by omega)
  rw [ite_eq_right comma] at hf
  have no : ¬∃ ts, args ys = .char ',' :: ts := mt (h.input.toTail.toTokens.begins 44).mpr comma
  unfold restOfList
  split
  · rename_i eq;exact (no ⟨_,eq⟩).elim
  obtain ⟨i,rfl⟩ := splitGas j 1
  obtain ⟨b,ha,_,path⟩ := hf.active.advance (rs:=[]) .refl (textstep%L.dimension_24 _) i
  rw [path]
  exact finishStatement hf.ok hf.input.toTail hf.input.aligned hf.source ha hf.cursor pending (by unfold budget at low;omega)

theorem correctLoop (steps : List Nat) : Loop P steps := by
  induction steps
  all_goals
    intro w shadow env r loc lines last n xs s m gas pending h len low
    obtain ⟨j,rfl⟩ := splitGas gas 3
    obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.dimension_4 _) (j+2)
    obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.dimension_8 _) (j+1)
    obtain ⟨u,hu,ku,eu⟩ := hb.step (textstep%L.dimension_12 _) j
    let t := ((s.put .X3 1).put .X6 64000).put .X30 textpc%L.dimension_16
    have fr : Frame s t [.X3,.X6,.X30] := by unfold t;keep_registers
    have ready := (h.move fr hu (ka.trans (kb.trans ku))).top (by simp [t,get_put])
    rw [ea,eb,eu]
  case nil =>
    have empty : args xs = [] := List.length_eq_zero_iff.mp (by simpa using len)
    have del := (Control.Path.empty h.input.toTail.toTokens).mp empty
    have bad : ¬ Defaults.alpha (head xs) := by
      rcases del with eq|eq|eq <;> rw [eq] <;> decide
    rw [run,loop,List.forIn_nil,Action.bind,Action.pure]
    exact badLookup ready bad (by unfold budget at low;omega)
  case cons i steps ih =>
    rw [one]
    exact Evaluation.lookup ready (dim:=true) (ret:=textpc%L.dimension_16)
      (by simp [t,get_put,flag]) (by simp [CPU.returnPC,t,get_put];rfl)
      (by omega) (afterName (next ih len))

end GWBasic.Proofs.Text.Dimension
