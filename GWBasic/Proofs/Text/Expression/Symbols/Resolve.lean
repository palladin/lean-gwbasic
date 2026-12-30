import GWBasic.Proofs.Text.Expression.Symbols.Primary

/-! Separate the binding-table search from evaluation of the name, subscripts and resulting cell. -/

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

open Interactive.Entry (leading)
variable {ctx : Context st dst ret}

open Temps (skipCost)
open Spec.Expression (indices closing)
variable {ptr : Nat} {done : Action.Done (List Nat × Code)}

open Spec.Action (fetch resolve)
variable {action : Action.Done Datum}


/-- The selected cell has a stable address. Its offset depends on the
older records, so prepending a new record leaves the address unchanged. -/
structure Selected (env : Spec.Environment) (sym : Symbol) (ix : List Nat)
    (b : Spec.Binding) (j i : Nat) : Prop where
  name : b.name = sym
  found : env.lookup sym (!ix.isEmpty) = some b
  index : b.offset ix = pure j
  valid : j < b.cells.size
  address : ∃ older, List.IsSuffix (b::older) env.bindings ∧
    i = Variables.address (b::older) + 56 + j * b.name.size

def Resolved (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (dst ret : Int64) (st : Stack) (n : Nat) (xs : Code)
    (sym : Symbol) (ix : List Nat) (pending : Spec.Pending) (done : Action.Done (Spec.Binding × Nat)) : Prop :=
  ∀ {env i s m gas} (b : Spec.Binding) (j : Nat),
    Top w env shadow r loc lines last dst st n xs ret s m →
    s.get .X19 = .ofNat 64 i → s.get .X15 = tag (typeOf (b.cells[j]?.getD sym.zero)) →
    Cell s i (b.cells[j]?.getD sym.zero) → Selected env sym ix b j i → budget st xs + 1300 ≤ gas →
    Matches (Related P) (done env (env.state w pending) (b,j))
      (Console.cycle .terminal gas (.running none m))

def Resolve (P : Invariant) : Prop :=
  ∀ {w shadow env r loc lines last dst ret st ptr sym ix n xs s m gas target}
    (ctx : Context st dst ret) (pending : Spec.Pending) (done : Action.Done (Spec.Binding × Nat)),
    Label r last ptr sym → Indices ix →
    Top w env shadow r loc lines last target (ctx.stack ptr false sym ix) n xs textpc%L.selectName s m →
    s.get .X7 = .ofNat 64 ix.length → budget st xs + 475000 ≤ gas →
    Resolved P w shadow r loc lines last dst ret st n xs sym ix pending done →
    Matches (Related P) (perform .terminal (env.state w pending) loc env (resolve w sym ix) done)
      (Console.cycle .terminal gas (.running none m))

theorem fetchNamed (lookup : Resolve P)
    (h : Top w env shadow r loc lines last target (ctx.stack ptr false sym ix)
      n xs textpc%L.selectName s m)
    (back : ret = textpc%L.readVariable_4)
    (id : Label r last ptr sym) (bounds : Indices ix) (named : sym.scalar ix = none)
    (count : s.get .X7 = .ofNat 64 ix.length) (cap : n+1+(args xs).length ≤ 255)
    (enough : budget st xs + 475000 ≤ gas) (used : Consumed zs xs)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (fetch w sym ix)
        (fun e state v => k e state (v,args xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  subst ret
  rw [fetch,named]
  simp only [Action.bind]
  apply lookup ctx pending _ id bounds h count enough
  intro env' i t u g b j top pos width cell _ low
  exact finishRead top cell pos width cap low used cont

end GWBasic.Proofs.Text.Expression.Symbols
