import GWBasic.Proofs.Text.Dimension.Source

/-! DIM rejects existing arrays and creates a fresh binding for missing ones. -/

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


open Symbols.Heap

theorem allocateArray (id : Label r last ptr sym) (lim : Indices ix) (nonempty : ix ≠ [])
    (h : Top w env shadow r loc lines last target (ctx.stack ptr true sym ix)
      n xs textpc%L.selectName s m)
    (rank : s.get .X7 = .ofNat 64 ix.length) (low : budget {} xs+475000 ≤ gas)
    (cont : ∀ {g t u}, Focus w (insert env sym ix) shadow r loc lines last n xs ret t u →
      budget {} xs+1300 ≤ g →
      Matches (Related P) (done (insert env sym ix) (env.state w pending) (fresh sym ix))
        (Console.cycle .terminal g (.running none u))) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (allocate w sym ix) done)
      (Console.cycle .terminal gas (.running none m)) := by
  have fit := h.active.saved.fits
  have enough := Nat.le_trans (allowance {} xs (env:=env) (by omega)) low
  obtain ⟨g,t,u,le,top,q,found,eq⟩ := lookup h id lim rank enough
  rw [eq]
  generalize ans : env.lookup sym (!ix.isEmpty) = result at found top
  cases found with
  | some record part key addr pos =>
    obtain ⟨i,rfl⟩ := splitGas g 1 (by unfold Heap.reserve at le;omega)
    obtain ⟨a,ha,ka,ea⟩ := top.machine.step (textstep%L.compareLetter_28 _) i (by simp only [site,Option.isSome_some,ite_true];decide +kernel)
    rw [q.mode,ite_eq_left (by decide)] at ha
    rw [ea,allocate,Action.bind,Action.environment]
    simp only [ans,Option.isSome_some,ite_true,Action.bind]
    exact Control.Messages.duplicateName.message (top.move (rs:=[]) .refl ha ka).active pending
      (by change 148+3*20 ≤ i;unfold Heap.reserve budget at le;omega)
  | none =>
    obtain ⟨i,rfl⟩ := splitGas g 2 (by unfold Heap.reserve at le;omega)
    obtain ⟨a,ha,ka,ea⟩ := top.machine.step (textstep%L.makeSymbol _) (i+1)
    have nz : ¬ (t.get .X7 == 0) = true := by
      rw [beq_iff_eq,q.rank]
      intro zero
      have empty := (widthEq ix.length 0 (by have := lim.1;omega) (by decide)).mp zero
      exact nonempty (List.length_eq_zero_iff.mp empty)
    rw [ite_eq_right nz] at ha
    obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.makeSymbol_4 _) i
    rw [q.mode,ite_eq_right (by decide)] at hb
    rw [ea,eb]
    apply create Control.Repair.correction done (top.move (rs:=[]) .refl hb (ka.trans kb)) q id lim ans le
    intro g t u ready _ _ pay
    obtain ⟨j,rfl⟩ := splitGas g 4
    obtain ⟨z,c,_,after,_,path⟩ := release ready j
    rw [path]
    exact cont (focus after) (by omega)

end GWBasic.Proofs.Text.Dimension
