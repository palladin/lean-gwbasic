import GWBasic.Proofs.Text.Expression.Symbols.Heap.Recover

/-! Commit a successful allocation and return the first cell while preserving the full expression context. -/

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


theorem commit (h : Top w env shadow r loc lines last target st n xs commitPC s m)
    (q : Query ptr dim sym ix s) (amt : Amount sym ix s) (lim : Indices ix)
    (old : s.get .X22 = .ofNat 64 (Variables.address env.bindings))
    (missing : env.lookup sym (!ix.isEmpty) = none)
    (ok : space w env sym ix) (id : Label r last ptr sym)
    (pos : s.get .X19 = .ofNat 64 (start (fresh sym ix) env.bindings)) (gas : Nat) :
    ∃ t u, Top w (insert env sym ix) shadow r loc lines last target st n xs resolved t u ∧
      t.get .X19 = .ofNat 64 (start (fresh sym ix) env.bindings+56) ∧ t.get .X15 = tag sym.kind ∧
      Console.cycle .terminal (gas+cost sym ix+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let p := start (fresh sym ix) env.bindings
  have fit : p+(fresh sym ix).size ≤ 61324 := by
    rw [show p + _ = _ from (below ok).2];unfold ceiling;omega
  have pl := (below ok).1
  obtain ⟨buf,_,le,lt⟩ := id.read h.source h.active.toLive
  have apart := away h.source h.active.toLive id
  have slot : Zero.Mapped m.data 65952 := ⟨_,h.active.saved.variables.head⟩
  obtain ⟨a,ha,ka,ea⟩ := publish h.machine slot pos (gas+cost sym ix+1)
  obtain ⟨b,hb,kb,eb⟩ := point ha pos (smaller _) (gas+cost sym ix)
  have f : Frame s (s.put .X27 (.ofNat 64 p)) [.X27] := Frame.refl.put (by decide)
  have size : Amount sym ix (s.put .X27 (.ofNat 64 p)) :=
    ⟨(f.reg _ (by decide)).trans amt.bytes,(f.reg _ (by decide)).trans amt.width,
      (f.reg _ (by decide)).trans amt.height⟩
  obtain ⟨t,u,patch,built,hu,ku,atCell,eu⟩ := build hb (q.keep f) size lim
    (by rw [get_put,ite_eq_left rfl]) ((f.reg _ (by decide)).trans pos)
    ((f.reg _ (by decide)).trans old) id.small (by omega) fit
    (by unfold p at *;omega) (buf.same f.mem) gas
  have fr := (Patch.frame f).trans patch
  rw [(below ok).2] at fr
  exact ⟨t,u,recover h hu ok id missing lim fr (ka.upper (kb.trans ku)) built,atCell,
    (fr.reg _ (by decide)).trans q.kind,ea.trans (eb.trans eu)⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
