import GWBasic.Proofs.Text.Expression.Symbols.Heap.Create

/-! A missing array fails immediately. An unbound scalar allocates exactly one default cell. -/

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

variable {ctx : Context st dst ret}

variable {dims : List Nat} {ans : Option Nat}

open Spec.Action (resolve allocate)
variable {done : Action.Done (Binding × Nat)}

open Interactive.Entry (Writes get_write byte_widen)


theorem missing (repair : Correction P)
    (h : Top w env shadow r loc lines last target (ctx.stack ptr false sym ix)
      n xs textpc%L.makeSymbol s m) (q : Query ptr false sym ix s)
    (id : Label r last ptr sym) (lim : Indices ix)
    (absent : env.lookup sym (!ix.isEmpty) = none) (low : reserve st xs env ≤ gas)
    (cont : Resolved P w shadow r loc lines last dst ret st n xs sym ix pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (resolve w sym ix) done)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 1 (by unfold reserve at low;omega)
  obtain ⟨u,hu,ku,eu⟩ := h.machine.step (textstep%L.makeSymbol _) j
  rw [eu,resolve,Action.bind,Action.environment]
  simp only [absent]
  cases ix with
  | cons a ix =>
    have nz : ¬ (s.get .X7 == 0) = true := by
      rw [beq_iff_eq,q.rank]
      intro eq
      have zero := (widthEq (a::ix).length 0 (by have := lim.1;omega) (by decide)).mp eq
      simp at zero
    rw [ite_eq_right nz] at hu
    unfold reserve at low
    obtain ⟨g,rfl⟩ := splitGas j 1
    obtain ⟨b,hb,kb,eb⟩ := hu.step (textstep%L.makeSymbol_4 _) g
    rw [q.mode,ite_eq_left (by decide)] at hb
    rw [eb]
    exact Control.Messages.badSubscript.message (h.move (rs:=[]) .refl hb (ku.trans kb)).active pending
      (by change 148+3*22 ≤ g;unfold budget at low;omega)
  | nil =>
    rw [q.rank,ite_eq_left (by decide)] at hu
    have top := h.move (rs:=[]) .refl hu ku
    change Matches _ (perform .terminal (env.state w pending) loc env
      (allocate w sym [] >>= fun b => pure (b,0)) done) _
    rw [Action.bind]
    apply create repair _ top q id lim absent (by omega)
    intro g t u ready pos ty le
    have record : Record t (fresh sym []) env.bindings :=
      ⟨Nat.le_trans (Nat.le_add_left _ _) ready.active.saved.fits,ready.active.saved.variables.bindings.1⟩
    exact finish ready rfl record (j:=0) ⟨[],rfl⟩
      (by simp [Spec.Environment.lookup,insert,fresh])
      (by rw [specOffset record.fields.2.2.2.1 lim];rfl)
      (by change 0<1;decide)
      (by simpa [position] using pos) ty le cont

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
