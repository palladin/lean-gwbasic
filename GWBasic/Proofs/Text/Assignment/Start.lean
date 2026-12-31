import GWBasic.Proofs.Text.Assignment.Source
import GWBasic.Proofs.Text.Assignment.Save
import GWBasic.Proofs.Text.Evaluation.Check
import GWBasic.Proofs.Text.Expression.Symbols.Heap.Correct

namespace GWBasic.Proofs.Text.Assignment

open Expression
open Core AArch64 Interactive
open Control (Active Tail Tokens SourceAt)
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState)
open Interactive.Entry.Flow (head split_spaces)
open Statement (Fragment normalized handler body Command Cursor)
open Spec (Code spaces Datum Symbol Binding NumericType)
open Record (unpack)
open Temps (Count skipCost)
open Spec.Session (perform)
open Evaluation
open Expression.Symbols
open Entry.Flow.Assignment (name)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat} {a n : Nat} {c : Char} {v : Datum}
  {fuel : Nat} {pending : Spec.Pending} {k : Success} {b : UInt8} {sym : Symbol} {ix : List Nat}
  {tail : Code} {i : Nat} {row : Binding} {older newer : List Binding} {j pos : Nat}
  {ty : NumericType} {letter : Fin 26}

/-! An assignment validates the equals sign, runs the shared evaluator, and checks its entire remaining input before writing. -/

verify_text L.storeNamed_8 .. L.storeNamed_12

theorem right (h : Top w env shadow r loc lines last dst {} n xs textpc%L.storeNamed_8 s m)
    (place : Place env sym ix pos) (addr : s.get .X19 = .ofNat 64 pos) (width : s.get .X15 = tag sym.kind)
    (enough : budget {} xs+1300 ≤ gas) :
    Matches (Related P) (rhs w loc lines (rest xs) sym ix (args xs) env (env.state w pending))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨a,b,fr,ha,ea⟩ := (focus h).require 61 textpc%L.storeNamed_16
    (textstep%L.storeNamed_8 _) (fun a => textstep%L.storeNamed_12 a) j
  rw [ea]
  by_cases eq : head xs = 61
  · rw [ite_eq_left eq] at ha
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char '=' :: ts := Control.Path.symbol h.input.toTail.toTokens eq
    obtain ⟨input,used,hi⟩ := h.input.punct (by decide)
    have top := ha.top ((fr.reg _ (by decide)).trans h.stack.top)
    have price : budget {} (spaces ts)+skipCost ts+69 ≤ j := by
      have := skipNext h.input.toTail
      have := used.shorter
      have := used.bytes
      unfold budget at *
      omega
    obtain ⟨g,rfl⟩ := splitGas j (7+skipCost ts+2)
    obtain ⟨t,u,last,init,run⟩ := save top (pos:=pos) (sym:=sym) ((fr.reg _ (by decide)).trans addr)
      ((fr.reg _ (by decide)).trans width) g
    rw [show g+(7+skipCost ts+2) = g+7+skipCost ts+2 by omega,run,hi,rhs]
    apply evaluate last init rfl pending _ (trimmed h.input.toTail.toTokens.tail).symm
      (by change budget {} (spaces ts) + 60 ≤ g;omega)
    intro e ys count q z v remaining consumed ready val pay
    rw [←used.next,←consumed.next]
    exact delivered ready place val (by unfold budget at pay;omega)
  · rw [ite_eq_right eq] at ha
    have no : ¬∃ ts, args xs = .char '=' :: ts := mt (h.input.toTail.toTokens.begins 61).mpr eq
    rw [rhs]
    · exact ha.active.syntaxError Control.Repair.correction pending (by unfold budget at enough;omega)
    · exact fun ts eq => no ⟨ts,eq⟩

/-! Both paths through symbol lookup select the exact address and width used by the assignment. -/

section
variable {target ret : Int64} {ptr : Nat} {caller : Caller} {ctx : Symbols.Context {caller} dst ret}
  {nextAt : Destination}

/-- After lookup the statement receives the exact destination and its type.
The caller can retain a register and its workspace through nested subscripts. -/
def Found (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (ret : Int64) (caller : Caller)
    (pending : Spec.Pending) (nextAt : Destination) : Prop :=
  ∀ {dst env n xs s m sym ix pos gas},
    Top w env shadow r loc lines last dst {caller} n xs ret s m →
    Place env sym ix pos → s.get .X19 = .ofNat 64 pos → s.get .X15 = tag sym.kind →
    budget {} xs+1300 ≤ gas →
    Matches (Related P) (nextAt (rest xs) sym ix (args xs) env (env.state w pending))
      (Console.cycle .terminal gas (.running none m))

theorem selectedKind (saved : Saved w env shadow s m) (chosen : Symbols.Selected env sym ix row j pos) :
    typeOf (row.cells[j]?.getD sym.zero) = sym.kind := by
  obtain ⟨older,⟨newer,eq⟩,_⟩ := chosen.address
  have fit := saved.fits
  have all := saved.variables.bindings
  rw [←eq,totals] at fit
  rw [←eq] at all
  have mem : Variables.entry (Variables.view s) row older := by
    clear fit eq
    induction newer with
    | nil => exact all.1
    | cons b tail ih => exact ih all.2
  have record : Heap.Record s row older := ⟨by omega,mem⟩
  rw [←chosen.name]
  exact (record.cell chosen.valid).1

theorem select (found : Found P w shadow r loc lines last ret caller pending nextAt)
    (h : Top w env shadow r loc lines last target (ctx.stack ptr false sym ix)
    n xs textpc%L.selectName s m) (id : Label r last ptr sym) (bounds : Indices ix)
    (array : sym.scalar ix = none) (count : s.get .X7 = .ofNat 64 ix.length)
    (enough : budget {} xs+475000 ≤ gas) :
    Matches (Related P) (resolveTarget w loc nextAt (rest xs) env (env.state w pending) (sym,ix,args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  simp only [resolveTarget,array,Option.isNone_none,ite_true]
  apply Heap.correct Control.Repair.correction ctx pending _ id bounds h count enough
  intro env' i t u g b j top addr width cell chosen low
  rw [selectedKind top.active.saved chosen] at width
  exact found top (.named array chosen) addr width low

theorem fixedSlot (found : Found P w shadow r loc lines last ret caller pending nextAt)
    (h : Top w env shadow r loc lines last target (ctx.stack ptr false sym [])
    n xs textpc%L.skipNameSpace_40 s m) (id : Label r last ptr sym)
    (scalarCase : (sym.scalar []).isSome) (width : s.get .X15 = tag sym.kind)
    (enough : budget {} xs+1316 ≤ gas) :
    Matches (Related P) (resolveTarget w loc nextAt (rest xs) env (env.state w pending) (sym,[],args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 12
  obtain ⟨letter,ty,ok,g,a,b,le,hb,pos,code,eb⟩ := Symbols.bank h id scalarCase width j
  obtain ⟨q,rfl⟩ := splitGas g 4
  obtain ⟨t,u,fr,top,_,eu⟩ := release hb q
  have kind := scalarKind ok
  rw [eb,eu]
  simp only [resolveTarget,ok,Option.isNone_some,Bool.false_eq_true,ite_false]
  apply found top (.bank letter ty ok kind) ((fr.reg _ (by decide)).trans pos) _ (by omega)
  rw [kind]
  exact (fr.reg _ (by decide)).trans code

end

/-! Evaluate subscripts and select a scalar bank or the named variable table before looking at the equals sign. -/

section
variable {ret : Int64} {caller : Caller} {nextAt : Destination} {zs : Code}

theorem parse (fuel : Nat) : Parse P fuel :=
  (recursion (P:=P) Control.Repair.correction (Expression.named Control.Repair.correction)
    (Binary.infixCase (Binary.applyOp Control.Repair.correction)) fuel).1

theorem afterNameWith (found : Found P w shadow r loc lines last ret caller pending nextAt) :
    AfterName P w shadow r loc lines last false ret zs pending
      (resolveTarget w loc nextAt (rest zs)) caller := by
  intro env dst ptr sym xs n s m gas ctx h id mode width len used enough
  obtain ⟨j,rfl⟩ := splitGas gas 3
  obtain ⟨t,u,fr,top,zero,eq⟩ := bracket h j
  rw [eq]
  by_cases paren : head xs = 40
  · rw [ite_eq_left paren] at top
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char '(' :: ts := Control.Path.symbol h.input.toTail.toTokens paren
    obtain ⟨_,_,hi⟩ := h.input.punct (by decide)
    rw [hi,Evaluation.indexed]
    apply Symbols.indexed Control.Repair.correction (parse (4*(args ts).length+3)) pending _ used top
      (by rw [hi,List.length_cons];omega) (by change budget {} _ + 475000 ≤ j;omega)
    intro env' ys ix target' n' s' m' g nonempty bounds consumed selected count room low
    have array : sym.scalar ix = none := by
      cases ix with
      | nil => exact False.elim (nonempty rfl)
      | cons => rfl
    rw [←consumed.next]
    exact select found selected id bounds array count low
  rw [ite_eq_right paren] at top
  have no : ¬∃ ts, args xs = .char '(' :: ts := mt (h.input.toTail.toTokens.begins 40).mpr paren
  rw [Evaluation.scalar no]
  obtain ⟨l,rfl⟩ := splitGas j 5
  obtain ⟨q,fq,path⟩ := scalarGate (dim:=false) (sym:=sym) ((fr.reg _ (by decide)).trans mode)
    ((fr.reg _ (by decide)).trans width) ((fr.reg _ (by decide)).trans len) id.small.2
  obtain ⟨g,b,le,hb,kb,eb⟩ := top.machine.walk path l
  have ready := top.move fq hb kb
  rw [eb]
  rw [←used.next]
  by_cases scalar : (sym.scalar []).isSome
  · rw [scalarPC,ite_eq_right (by decide),ite_eq_left scalar] at ready
    exact fixedSlot found ready id scalar ((fq.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans width)) (by omega)
  rw [scalarPC,ite_eq_right (by decide),ite_eq_right scalar] at ready
  exact select found ready id (by simp [Indices]) (by simpa using scalar)
    ((fq.reg _ (by decide)).trans zero) (by omega)

theorem afterName :
    AfterName P w shadow r loc lines last false textpc%L.storeNamed_8 zs pending
      (resolved w loc lines (rest zs)) :=
  afterNameWith (nextAt:=rhs w loc lines) (fun h place addr width enough =>
    right h place addr width enough)

end

/-! Explicit and implicit assignments share the same target lookup and right-hand side. -/

verify_text L.let .. L.assign
verify_text L.storeNamed .. L.storeNamed_4

def run (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  perform .terminal (env.state w pending) loc env (Spec.Session.assignment w (args xs))
    (continueAt loc lines (rest xs))

theorem assign (h : Focus w env shadow r loc lines last 0 xs textpc%L.assign s m)
    (enough : budget {} xs+4 ≤ gas) :
    Matches (Related P) (run w env pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 4
  obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.assign _) (j+3)
  obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.storeNamed _) (j+2)
  obtain ⟨c,hc,kc,ec⟩ := hb.step (textstep%L.storeNamed_4 _) (j+1)
  obtain ⟨d,hd,kd,ed⟩ := hc.step (textstep%L.named _) j
  let t := ((s.put .X6 64000).put .X30 textpc%L.storeNamed_8).put .X3 0
  have fr : Frame s t [.X6,.X30,.X3] := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  have top := (h.move fr hd (ka.trans (kb.trans (kc.trans kd)))).top (by simp [t,get_put])
  rw [run,source,ea,eb,ec,ed]
  exact Evaluation.lookup top (by simp [t,get_put,flag])
    (by simp [t,CPU.returnPC,get_put];rfl) (by omega) afterName

theorem explicitSpec (cmd : Command w env) (start : normalized cmd.row = .keyword .letVar :: xs)
    (tokens : Tokens xs) :
    cmd.spec = run w env cmd.pending cmd.loc cmd.following (spaces xs) := by
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword .letVar :: unpack xs at parsed
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed,run,args,rest,←tokens.source,split_spaces]
  rfl

theorem explicit (cmd : Command w env)
    (start : handler (body cmd.row) = .letVar)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following textpc%L.let s m)
    (cur : Cursor last (body cmd.row) s) (scratch : Count m.data 0) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,first,tokens⟩ := Control.starts (k:=.letVar) cmd.ok start
  rw [explicitSpec cmd first tokens]
  rw [Statement.physical cmd.ok,first] at cur
  have input := Expression.keyword cmd.ok first
  have tail := Tail.start cmd.ok
  rw [first] at tail
  have cost := skipNext tail
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs) (by unfold Statement.reserve at enough;omega)
  obtain ⟨t,u,h,eq⟩ := Focus.beginArgs cmd.ok input tokens src a (b:=136) cur scratch
    (dst:=textpc%L.assign) (textstep%L.let _) j
  rw [eq]
  exact assign h (by unfold Statement.reserve at enough;have := Evaluation.bound input;omega)

end GWBasic.Proofs.Text.Assignment
