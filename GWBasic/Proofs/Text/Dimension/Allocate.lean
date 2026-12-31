import GWBasic.Proofs.Text.Evaluation.End
import GWBasic.Proofs.Text.Evaluation.Check

namespace GWBasic.Proofs.Text.Dimension

open Expression
open Core AArch64 Interactive
open Interactive.Entry (splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment)
open Spec (Code spaces Symbol Binding)
open Interactive.Entry.Flow (size)
open Spec.Session (perform lift)
open Evaluation
open Spec.Action (allocate)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat} {a n : Nat} {c : Char}
  {pending : Spec.Pending} {b : UInt8} {rs : List XReg} {sym : Symbol} {ix steps : List Nat}
  {tail : Code} {i : Nat}

/-! Unroll the specification's DIM list one declaration at a time. -/

abbrev State := Option Unit × Code

def item (w : Spec.Workspace) (_ : Nat) (st : State) : Spec.Action (ForInStep State) := do
  let rest := st.2
  let (s, ix, tail) ← Spec.Expression.target w rest
  Spec.Action.expect (!ix.isEmpty)
  discard (allocate w s ix)
  if tail.isEmpty then return .done (some (), rest)
  let .char ',' :: more := tail | do
    throw (.basic .syntaxError)
    return .yield (none,rest)
  return .yield (none, spaces more)

def loop (w : Spec.Workspace) (steps : List Nat) (xs : Code) : Spec.Action Unit := do
  let st ← forIn steps (none,xs) (item w)
  match st.1 with
  | some r => pure r
  | none => throw (.basic .syntaxError)

theorem setup : Spec.Session.setup "DIM" w xs = loop w (List.range' 0 xs.length) xs := by
  rw [Spec.Session.setup]
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  unfold loop
  congr 1
  funext st
  obtain ⟨_|x,tail⟩ := st <;> rfl

theorem ignoreResult (x : Spec.Action Binding) : discard x = x >>= fun _ => pure PUnit.unit := by
  rfl

def run (w : Spec.Workspace) (pending : Spec.Pending) (loc : Option Nat)
    (lines : List Spec.Line) (tail : Code) (steps : List Nat) (env : Runtime) (xs : Code) :=
  perform .terminal (env.state w pending) loc env (loop w steps xs) (resume loc lines tail)

def restOfList (w : Spec.Workspace) (loc : Option Nat) (lines : List Spec.Line) (tail : Code) (steps : List Nat)
    (xs : Code) : Action.Done Binding := fun env st _ =>
  match xs with
  | .char ',' :: more => perform .terminal st loc env (loop w steps (spaces more)) (resume loc lines tail)
  | _ => finish loc lines tail env st xs

def declare (w : Spec.Workspace) (loc : Option Nat) (lines : List Spec.Line) (tail : Code) (steps : List Nat) :
    Action.Done (Symbol × List Nat × Code) := fun env st data =>
  if data.2.1.isEmpty then lift env (Spec.report .terminal st loc .syntaxError)
  else perform .terminal st loc env (allocate w data.1 data.2.1)
    (restOfList w loc lines tail steps data.2.2)

theorem one : run w pending loc lines tail (i::steps) env xs =
    perform .terminal (env.state w pending) loc env (Spec.Expression.target w xs)
      (declare w loc lines tail steps) := by
  rw [run,loop,List.forIn_cons]
  simp only [item,Action.bind,ignoreResult,Action.pure]
  congr 1
  funext e st data
  obtain ⟨s,ix,ys⟩ := data
  cases ix with
  | nil => rfl
  | cons i ix =>
    simp only [declare,List.isEmpty_cons,Bool.false_eq_true,ite_false]
    simp only [Spec.Action.expect,Bool.not_false,ite_true,Action.pure]
    congr 1
    funext d u b
    cases ys with
    | nil => rfl
    | cons t ts =>
      unfold restOfList
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false]
      split
      · rename_i h
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        simp only [Action.pure,loop,Action.bind]
      · rfl

/-! DIM rejects existing arrays and creates a fresh binding for missing ones. -/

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
