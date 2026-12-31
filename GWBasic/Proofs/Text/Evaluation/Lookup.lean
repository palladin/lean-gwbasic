import GWBasic.Proofs.Text.Evaluation.Target

/-! Enter name lookup from a statement, preserving the cursor on invalid targets. -/

namespace GWBasic.Proofs.Text.Evaluation

open Expression
open Core AArch64 Interactive
open Control (Live)
open Interactive.Entry (splitGas)
open Kraken.AArch64 (MachineState)
open Interactive.Entry.Flow (head size)
open Statement (Fragment)
open Spec (Code Symbol)
open Spec.Session (perform lift)
open Control.Reference (keep)
open Expression.Symbols

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs : Code} {P : Invariant} {last : Nat} {a n : Nat} {pending : Spec.Pending} {b : UInt8}
  {sym : Symbol} {letter : Fin 26} {cs : List Char} {done : Action.Done Target} {ret : Int64}
  {dim : Bool} {caller : Caller}

theorem Focus.withCaller (h : Focus w env shadow r loc lines last n xs pc s m)
    (empty : s.get .X6 = 64000) (saved : caller.Live env s m.data) :
    Top w env shadow r loc lines last (CPU.returnPC s .X28) {caller} n xs pc s m :=
  ⟨h.ok,h.input,h.source,h.active,h.cursor,h.counter,h.capacity,
    ⟨bytesAt.nil,empty,Nat.zero_le _,by simp,⟨by change 196608 ≤ 262144;decide,Nat.le_refl _,by change 262144 % 16 = 0;rfl,by simp⟩⟩,
    by have := h.input.length;change 2 * 0 + 11 * (args xs).length ≤ 11 * 255;omega,rfl,
    by have := h.input.length;change 196608 + 256 + 128 * (args xs).length ≤ 262144;omega,saved⟩

theorem Focus.top (h : Focus w env shadow r loc lines last n xs pc s m)
    (empty : s.get .X6 = 64000) :
    Top w env shadow r loc lines last (CPU.returnPC s .X28) {} n xs pc s m :=
  h.withCaller empty Caller.empty

theorem badLookup (h : Top w env shadow r loc lines last dst {caller} n xs textpc%L.lookup s m)
    (bad : ¬Defaults.alpha (head xs)) (enough : 2000008 ≤ gas) :
    Matches (Related P) (lift env (Spec.report .terminal (env.state w pending) loc .syntaxError))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 8
  obtain ⟨b,hb,sp,kb,_,eb⟩ := Symbols.save h.machine (p:=262048) (Calls.Space.live h) (by decide) (j+3)
  obtain ⟨g,t,u,le,fr,hu,ku,eu⟩ := Symbols.bad hb h.cursor bad j
  have ready := (kb.trans (.upper ku)).active h.active fr hu (sp.keep ku)
  rw [eb,eu]
  exact ready.syntaxError Control.Repair.correction pending (by omega)

def AfterName (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (dim : Bool) (ret : Int64) (zs : Code)
    (pending : Spec.Pending) (done : Action.Done Target) (caller : Caller := {}) : Prop :=
  ∀ {env dst ptr sym xs n s m gas} (ctx : Symbols.Context {caller} dst ret),
    Top w env shadow r loc lines last dst (ctx.stack ptr dim sym []) n xs textpc%L.skipNameSpace_8 s m →
    Label r last ptr sym → s.get .X3 = flag dim → s.get .X15 = tag sym.kind →
    s.get .X20 = .ofNat 64 sym.name.length → Consumed zs xs → budget {} xs+475008 ≤ gas →
    Matches (Related P) (perform .terminal (env.state w pending) loc env (subscripts w sym (args xs)) done)
      (Console.cycle .terminal gas (.running none m))

theorem lookup (h : Top w env shadow r loc lines last dst {caller} n xs textpc%L.lookup s m)
    (mode : s.get .X3 = flag dim) (back : CPU.returnPC s .X30 = ret)
    (enough : budget {} xs ≤ gas) (cont : AfterName P w shadow r loc lines last dim ret xs pending done caller) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.target w (args xs)) done) (Console.cycle .terminal gas (.running none m)) := by
  by_cases a : Defaults.alpha (head xs)
  · obtain ⟨letter,cs,xs,rfl,id⟩ := scan h.input a
    have price := pay {} h.input id
    have used := (suffix id).2.1
    have lbl := label (env:=env) h.input id h.cursor.size
    obtain ⟨j,rfl⟩ := splitGas gas (scanCost cs xs)
    obtain ⟨ctx,g,z,u,le,ready,mode',width,len,eq⟩ := prepare h id mode back j
    rw [targetName id,eq]
    exact cont ctx ready lbl mode' width len used (by omega)
  rw [invalid h.input a]
  exact badLookup h a (by unfold budget at enough;omega)

end GWBasic.Proofs.Text.Evaluation
