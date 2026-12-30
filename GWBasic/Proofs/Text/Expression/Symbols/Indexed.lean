import GWBasic.Proofs.Text.Expression.Symbols.Second

/-! The complete one- and two-dimensional subscript parser, including nested expressions. -/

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


theorem indexed (repair : Correction P) (sub : Parse P fuel)
    (pending : Spec.Pending) (done : Action.Done (List Nat × Code))
    (used : Consumed zs (.char '(' :: xs))
    (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym [])
      n (.char '(' :: xs) textpc%L.indexedName s m)
    (depth : 4*(args (.char '(' :: xs)).length ≤ fuel+1)
    (enough : budget st (.char '(' :: xs) + 475000 ≤ gas)
    (cont : Result P w shadow r loc lines last ctx ptr dim sym zs pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (indices w (fuel+1) (args xs)) done)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨input,paren,_⟩ := h.input.punct (by decide)
  have pay := Calls.price st h.input paren
  have shorter := paren.shorter
  obtain ⟨q,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨a,d,_,_,ready,step⟩ := Calls.advance h (by decide)
    (next:=textpc%L.indexedName_4) (textstep%L.indexedName _) q
  rw [step,first h.input.toTail.toTokens.tail input]
  apply Calls.indexArgument repair sub pending _ ready (Calls.room h.room paren)
    (next:=textpc%L.indexedName_8) (textstep%L.indexedName_4 _)
    (by have := h.depth;omega) (by omega) (by rw [ctx.credit];omega)
  intro env' ys n' s' m' i g consumed parsed value small left
  rw [ctx.credit] at left
  obtain ⟨l,rfl⟩ := splitGas g 1
  obtain ⟨z,hz,ez⟩ := firstIndex parsed value l
  rw [ez]
  exact second repair sub pending done ((used.trans paren).trans consumed) small hz
    (by have := consumed.shorter;omega) (by omega) cont

end GWBasic.Proofs.Text.Expression.Symbols
