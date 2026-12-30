import GWBasic.Proofs.Text.Expression.Symbols.Resolve

/-! Dispatch to a subscripted lookup, a named scalar or the fixed numeric bank. -/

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


theorem choose (repair : Correction P) (lookup : Resolve P) (sub : ∀ i ≤ fuel, Parse P i)
    (h : Top w env shadow r loc lines last target (ctx.stack ptr false sym [])
      n xs textpc%L.skipNameSpace_8 s m)
    (back : ret = textpc%L.readVariable_4)
    (id : Label r last ptr sym) (mode : s.get .X3 = 0)
    (width : s.get .X15 = tag sym.kind) (len : s.get .X20 = .ofNat 64 sym.name.length)
    (cap : n+1+(args xs).length ≤ 255) (used : Consumed zs xs)
    (depth : 4*(args zs).length ≤ fuel) (enough : budget st xs + 475008 ≤ gas)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (value w fuel sym (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 3
  obtain ⟨t,u,fr,top,zero,eq⟩ := bracket h j
  rw [eq]
  by_cases paren : head xs = 40
  · rw [ite_eq_left paren] at top
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char '(' :: ts := Control.Path.symbol h.input.toTail.toTokens paren
    obtain ⟨_,_,hi⟩ := h.input.punct (by decide)
    have := used.shorter
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [hi,subscript]
      apply indexed repair (sub fuel (by omega)) pending _ used top (by omega) (by omega)
      intro env' ys ix target' n' s' m' g nonempty bounds consumed selected count room low
      have named : sym.scalar ix = none := by
        cases ix with
        | nil => exact False.elim (nonempty rfl)
        | cons => rfl
      exact fetchNamed lookup selected back id bounds named count room low consumed cont
  rw [ite_eq_right paren] at top
  have no : ¬∃ ts, args xs = .char '(' :: ts := mt (h.input.toTail.toTokens.begins 40).mpr paren
  rw [plain no]
  obtain ⟨l,rfl⟩ := splitGas j 5
  obtain ⟨q,fq,path⟩ := scalarGate (dim:=false) (sym:=sym) ((fr.reg _ (by decide)).trans mode)
    ((fr.reg _ (by decide)).trans width) ((fr.reg _ (by decide)).trans len) id.small.2
  obtain ⟨g,b,le,hb,kb,eb⟩ := top.machine.walk path l
  have ready := top.move fq hb kb
  rw [eb]
  by_cases scalar : (sym.scalar []).isSome
  · rw [scalarPC,ite_eq_right (by decide),ite_eq_left scalar] at ready
    exact readBank ready back id scalar ((fq.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans width))
      cap (by omega) used cont
  rw [scalarPC,ite_eq_right (by decide),ite_eq_right scalar] at ready
  exact fetchNamed lookup ready back id (by simp [Indices]) (by simpa using scalar)
    ((fq.reg _ (by decide)).trans zero) cap (by omega) used cont

end GWBasic.Proofs.Text.Expression.Symbols
