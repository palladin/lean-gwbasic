import GWBasic.Proofs.Text.Expression.Symbols.Heap.Head

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live Correction)
open Interactive.Entry (Frame get_put splitGas)
open Interactive.Entry.Flow (head size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment)
open Spec (Code Symbol)
open Spec.Session (perform)
open Temps (At)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst target : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d e : MachineData}
  {gas n a i j p last : Nat} {P : Invariant} {r : Fragment} {xs : Code} {c : Char} {b : UInt8}
  {st : Stack} {pending : Spec.Pending} {k : Success} {rs : List XReg} {sym : Symbol}
  {ix : List Nat} {ret : Int64} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (occupied)
open Spec.Action (resolve allocate)

variable {x : Word} {ptr : Nat} {ctx : Context st dst ret} {ans : Option Nat}
  {done : Action.Done (Binding × Nat)}

/-! Re-establish the complete expression invariant in the environment with the new binding. -/

theorem rebuild (mem : st.Live n s d) (room : st.room xs)
    (fr : Patch s t p (ceiling env)) (high : Published d e p) : st.Live n t e := by
  have bound := Stack.limit room
  refine ⟨fr.keep mem.bytes (by omega) (.inr (by unfold ceiling;omega)),
    (fr.reg _ (by decide)).trans mem.top,mem.floor,?_,high.native mem.native⟩
  intro i str present
  obtain ⟨lt,slot⟩ := mem.saved i str present
  exact ⟨lt,high.string slot⟩

theorem recover (h : Top w env shadow r loc lines last target st n xs pc s m)
    (after : At n resolved t u) (ok : space w env sym ix) (id : Label r last ptr sym)
    (missing : env.lookup sym (!ix.isEmpty) = none)
    (lim : Indices ix) (fr : Patch s t (start (fresh sym ix) env.bindings) (ceiling env))
    (high : Published m.data u.data (start (fresh sym ix) env.bindings))
    (built : Built t (start (fresh sym ix) env.bindings) sym ix env.bindings) :
    Top w (insert env sym ix) shadow r loc lines last target st n xs resolved t u := by
  have lo := (below ok).1
  have min : 1024 ≤ start (fresh sym ix) env.bindings := by unfold floor at lo;omega
  have hi : ceiling env ≤ 61324 := Nat.sub_le ..
  have old := h.active
  have vars := old.saved.variables
  have store : Variables (insert env sym ix) t u.data :=
    ⟨high.head,(high.memory _ _ (by decide) (by decide) (by decide)).trans vars.segment,
      fun i => (fr.read _ (by omega) (.inl (by omega))).trans (vars.types i),
      installed ok id lim fr built vars.bindings,vars.segmentBound,
      Variables.Unique.add (env:=env) (b:=fresh sym ix) vars.unique (by simpa [fresh] using missing)⟩
  have pers := old.saved.persistent.keep high.stable ⟨_,after.area.count⟩
  have saved : Text.Saved w (insert env sym ix) shadow t u :=
    ⟨old.saved.table,old.saved.cells,fits ok,
      ⟨pers.scratch,pers.mapped,pers.guest,pers.width,pers.bar⟩,store⟩
  have live : Live w (insert env sym ix) shadow resolved t u st.sp :=
    ⟨saved,fr.stored lo old.toLive,(fr.reg _ (by decide)).trans old.limit,
      after.rep,after.area.base,high.stack.trans old.here.stack,
      (high.memory _ _ (by decide) (by decide) (by decide)).trans old.here.slot,
      fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  have active : Active w (insert env sym ix) shadow loc lines resolved t u st.sp :=
    ⟨live,old.origin.keep (fr.reg _ (by decide)) (fr.reg _ (by decide)) (fr.reg _ (by decide)),
      (fr.reg _ (by decide)).trans old.column,old.frames.preserve
        (fun buf region => fr.keep buf (by omega) (by omega))⟩
  refine ⟨h.ok,h.input,fr.source hi h.source,active,fr.cursor lo hi h.source old.toLive h.input h.cursor,
    after.area.count,h.capacity,rebuild h.stack h.room fr high,h.room,
    by rw [CPU.returnPC,fr.reg _ (by decide)];exact h.link,h.depth,?_⟩
  refine ⟨fun x eq => (fr.reg _ (by decide)).trans (h.saved.reg x eq),?_⟩
  intro b a eq
  obtain ⟨prev,mem⟩ := h.saved.history b a eq
  exact ⟨.add (fresh sym ix) prev (by simpa [fresh] using missing),
    mem.trans (fun p k lo up => high.memory p k (by omega) (by omega) (.inr (by omega)))
      ⟨fun buf _ fits => fr.keep buf (by omega) (.inl (by omega))⟩⟩

/-! Commit a successful allocation and return the first cell while preserving the full expression context. -/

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

/-! Allocation charges name lookup to occupied bytes and initialization to the remaining free bytes. -/

def reserve (st : Stack) (xs : Code) (env : Runtime) :=
  budget st xs + 25000 + 4*(60300-occupied env.bindings)

theorem allowance (st : Stack) (xs : Code) (fit : occupied env.bindings ≤ 60300) :
    reserve st xs env + 7*occupied env.bindings + 5 ≤ budget st xs + 475000 := by
  unfold reserve; omega

theorem create (repair : Correction P) (action : Action.Done Binding)
    (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix) n xs textpc%L.sizeSymbol s m)
    (q : Query ptr dim sym ix s) (id : Label r last ptr sym) (lim : Indices ix)
    (missing : env.lookup sym (!ix.isEmpty) = none) (low : reserve st xs env ≤ gas+2)
    (cont : ∀ {g t u}, Top w (insert env sym ix) shadow r loc lines last target (ctx.stack ptr dim sym ix)
        n xs resolved t u →
      t.get .X19 = .ofNat 64 (start (fresh sym ix) env.bindings+56) → t.get .X15 = tag sym.kind →
      budget st xs+1304 ≤ g → Matches (Related P) (action (insert env sym ix) (env.state w pending) (fresh sym ix))
        (Console.cycle .terminal g (.running none u))) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (allocate w sym ix) action)
      (Console.cycle .terminal gas (.running none m)) := by
  unfold reserve at low
  obtain ⟨j,rfl⟩ := splitGas gas 10
  obtain ⟨g,t,u,le,top,query,amt,eq⟩ := calculate h q lim j
  obtain ⟨l,rfl⟩ := splitGas g 8
  obtain ⟨a,z,b,la,guarded,request,size,old,pos,ea⟩ := capacity top query lim amt l
  rw [eq,ea,allocate_eq action missing]
  by_cases ok : space w env sym ix
  case neg =>
    rw [ite_eq_right ok] at guarded ⊢
    exact Control.Active.fail repair .memory guarded.active pending (by unfold budget at low;omega)
  rw [ite_eq_left ok] at guarded ⊢
  have pay : budget st xs + 1304 + (cost sym ix + 2) ≤ a := by
    have := id.small
    unfold cost payloadSize
    unfold space at ok
    omega
  obtain ⟨f,rfl⟩ := splitGas a (cost sym ix + 2)
  obtain ⟨out,c,hc,atCell,ty,ec⟩ := commit guarded request size lim old missing ok id (pos ok) f
  rw [←Nat.add_assoc f,ec]
  exact cont hc atCell ty (by omega)

/-! A missing array fails immediately. An unbound scalar allocates exactly one default cell. -/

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

/-! Universal name resolution starting at selectName, for every workspace satisfying the representation invariant. -/

theorem correct (repair : Correction P) : Resolve P := by
  intro w shadow env r loc lines last dst ret st ptr sym ix n xs s m gas target ctx pending done
    id lim h rank low cont
  have fit := h.active.saved.fits
  have enough := Nat.le_trans (allowance st xs (env:=env) (by omega)) low
  obtain ⟨g,t,u,le,top,q,found,eq⟩ := lookup h id lim rank enough
  rw [eq]
  generalize ans : env.lookup sym (!ix.isEmpty) = result at found top
  cases found with
  | none => exact missing repair top q id lim ans le cont
  | some record part key ptr pos =>
    exact existing top q record part key lim ans ptr pos (by unfold reserve at le;omega) cont

end Heap
end GWBasic.Proofs.Text.Expression.Symbols
