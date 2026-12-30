import GWBasic.Proofs.Text.Expression.Symbols.Heap.Tests
import GWBasic.Proofs.Text.Expression.Symbols.Bank

/-! The saved source pointer and type survive evaluation of nested array indices. -/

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


structure Query (ptr : Nat) (dim : Bool) (sym : Symbol) (ix : List Nat) (s : CPU.State) : Prop where
  mode : s.get .X3 = flag dim
  name : s.get .X5 = .ofNat 64 ptr
  rank : s.get .X7 = .ofNat 64 ix.length
  length : s.get .X8 = .ofNat 64 sym.name.length
  kind : s.get .X15 = tag sym.kind

theorem Query.keep (q : Query ptr dim sym ix s) (fr : Frame s t rs)
    (keep : ∀ r ∈ [XReg.X3,.X5,.X7,.X8,.X15], r ∉ rs := by decide) : Query ptr dim sym ix t :=
  ⟨(fr.reg _ (keep _ (by decide))).trans q.mode,(fr.reg _ (keep _ (by decide))).trans q.name,
    (fr.reg _ (keep _ (by decide))).trans q.rank,(fr.reg _ (keep _ (by decide))).trans q.length,
    (fr.reg _ (keep _ (by decide))).trans q.kind⟩

verify_text L.selectName_4 .. L.selectName_4

theorem select (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix)
    n xs textpc%L.selectName s m) (rank : s.get .X7 = .ofNat 64 ix.length) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix) n xs textpc%L.matchSymbol t u ∧
      Query ptr dim sym ix t ∧ t.get .X19 = .ofNat 64 (Variables.address env.bindings) ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have sp : Space m.data ctx.p := Space.live h
  have ss := slots h
  have a := (ss (ctx.p+32) (.ofNat 64 ptr) (by simp [Context.slots])).2.2
  have b := (ss (ctx.p+40) (flag dim) (by simp [Context.slots])).2.2
  have lo := sp.lower
  have hi := ctx.upper
  have le := ctx.offset
  have c := (ss (ctx.p+48) (.ofNat 64 sym.name.length) (by simp [Context.slots])).2.2
  have d := (ss (ctx.p+56) (tag sym.kind) (by simp [Context.slots])).2.2
  obtain ⟨l,hl,kl,el⟩ := Calls.two h.machine sp .X5 .X3 32 a b (gas+3)
  obtain ⟨v,hv,kv,ev⟩ := hl.step (textstep%L.selectName_4 _) (gas+2)
  have f := kl.trans kv
  obtain ⟨z,hz,kz,ez⟩ := Calls.two hv (sp.keep f) .X8 .X15 48
    (c.keep (by omega) f) (d.keep (by omega) f) (gas+1)
  have g := f.trans kz
  have head : HasWord z.data 65952 (Variables.address env.bindings) :=
    (g.memory _ _ (by decide) (by decide)).trans h.active.saved.variables.head
  obtain ⟨u,hu,ku,eu⟩ := hz.assign (loadHead hz.area.base head) gas
  have base : s.get .X25 = 0 := h.machine.rep.safe.base
  refine ⟨_,u,h.move (rs:=[.X3,.X5,.X8,.X15,.X19]) (by keep_registers) hu (g.trans ku),
    ?_,by simp [get_put],el.trans (ev.trans (ez.trans eu))⟩
  constructor <;> simp [get_put,base,rank]

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
