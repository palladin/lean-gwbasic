import GWBasic.Proofs.Text.Expression.Symbols.IndexSpec

/-! A closing parenthesis is required before lookup and must advance past any spaces. -/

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


verify_text L.nameClosing .. L.nameClosing_8

theorem finish (repair : Correction P) (pending : Spec.Pending) (done : Action.Done (List Nat × Code))
    (nonempty : ix ≠ []) (ok : Indices ix) (used : Consumed zs xs)
    (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix) n xs textpc%L.nameClosing s m)
    (count : s.get .X7 = .ofNat 64 ix.length) (enough : budget st xs + 475002 ≤ gas)
    (cont : Result P w shadow r loc lines last ctx ptr dim sym zs pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (close ix (args xs)) done)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,fr,_,top,eq⟩ := Calls.check h 41 textpc%L.nameClosing_8
    (textstep%L.nameClosing _) (fun a => textstep%L.nameClosing_4 a) i
  rw [eq]
  by_cases endArg : head xs = 41
  case neg =>
    rw [ite_eq_right endArg] at top
    have no : ¬∃ ts, args xs = .char ')' :: ts := mt (h.input.toTail.toTokens.begins 41).mpr endArg
    rw [close,closing]
    · exact top.active.syntaxError repair pending (by unfold budget at enough;omega)
    · exact fun ts e => no ⟨ts,e⟩
  rw [ite_eq_left endArg] at top
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ')' :: ts := Control.Path.symbol h.input.toTail.toTokens endArg
  obtain ⟨_,paren,start⟩ := h.input.punct (by decide)
  have pay := Calls.price st h.input paren
  obtain ⟨j,rfl⟩ := splitGas i (skipCost ts)
  obtain ⟨a,b,fa,_,ready,step⟩ := Calls.advance top (by decide)
    (next:=textpc%L.selectName) (textstep%L.nameClosing_8 _) j
  rw [step,start,close,closing,←trimmed h.input.toTail.toTokens.tail]
  exact cont nonempty ok (used.trans paren) ready ((fa.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans count))
    (by have := h.capacity;have := paren.shorter;omega) (by omega)

end GWBasic.Proofs.Text.Expression.Symbols
