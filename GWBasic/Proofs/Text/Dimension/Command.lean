import GWBasic.Proofs.Text.Dimension.Allocate
import GWBasic.Proofs.Text.Evaluation.Lookup
import GWBasic.Proofs.Text.Evaluation.Atom
import GWBasic.Proofs.Text.Control.Marker
import GWBasic.Proofs.Text.Screen.KeySpec
import GWBasic.Proofs.Text.Statement.Handler

namespace GWBasic.Proofs.Text.Dimension

open Expression
open Core AArch64 Interactive
open Control (Active Tail Tokens SourceAt)
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Flow (Shape head splitArgs split_spaces space_free)
open Statement (Fragment normalized handler body Command Cursor)
open Spec (Code spaces Symbol Binding)
open Record (unpack)
open Temps (Count skipCost)
open Screen (mark)
open Evaluation
open Spec.Action (allocate)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat} {a n : Nat} {fuel : Nat}
  {pending : Spec.Pending} {b : UInt8} {rs : List XReg} {sym : Symbol} {ix steps : List Nat}
  {tail : Code} {i : Nat}

/-! Require dimensions, evaluate each subscript, and allocate the declared array. -/

section
open Expression.Symbols

variable {target ret : Int64} {ptr : Nat} {ctx : Symbols.Context {} dst ret}
  {done : Action.Done Binding} {zs : Code} {letter : Fin 26} {cs : List Char}

variable {action : Action.Done Target}

def Next (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (zs : Code)
    (pending : Spec.Pending) (steps : List Nat) : Prop :=
  ∀ {env ys n s m gas} (binding : Binding), Consumed zs ys →
    Focus w env shadow r loc lines last n ys textpc%L.dimension_16 s m →
    budget {} ys+1300 ≤ gas →
    Matches (Related P) (restOfList w loc lines (rest zs) steps (args ys) env (env.state w pending) binding)
      (Console.cycle .terminal gas (.running none m))

theorem parse (fuel : Nat) : Parse P fuel :=
  (recursion (P:=P) Control.Repair.correction (named Control.Repair.correction)
    (Binary.infixCase (Binary.applyOp Control.Repair.correction)) fuel).1

theorem afterName (cont : Next P w shadow r loc lines last zs pending steps) :
    AfterName P w shadow r loc lines last true textpc%L.dimension_16 zs pending
      (declare w loc lines (rest zs) steps) := by
  intro env dst ptr sym xs n s m gas ctx h id mode width len used enough
  obtain ⟨j,rfl⟩ := splitGas gas 3
  obtain ⟨t,u,fr,top,_,eq⟩ := bracket h j
  rw [eq]
  by_cases paren : head xs = 40
  · rw [ite_eq_left paren] at top
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char '(' :: ts := Control.Path.symbol h.input.toTail.toTokens paren
    obtain ⟨_,_,hi⟩ := h.input.punct (by decide)
    rw [hi,Evaluation.indexed]
    apply Symbols.indexed Control.Repair.correction (parse (4*(args ts).length+3)) pending _ used top
      (by rw [hi,List.length_cons];omega) (by omega)
    intro env' ys ix target' n' s' m' g nonempty bounds consumed selected count room low
    simp only [declare,List.isEmpty_eq_false_iff.mpr nonempty,Bool.false_eq_true,ite_false]
    apply allocateArray id bounds nonempty selected count low
    intro g t u ready pay
    exact cont _ consumed ready pay
  rw [ite_eq_right paren] at top
  have no : ¬∃ ts, args xs = .char '(' :: ts := mt (h.input.toTail.toTokens.begins 40).mpr paren
  rw [Evaluation.scalar no]
  obtain ⟨l,rfl⟩ := splitGas j 5
  obtain ⟨q,fq,path⟩ := scalarGate (dim:=true) (sym:=sym) ((fr.reg _ (by decide)).trans mode)
    ((fr.reg _ (by decide)).trans width) ((fr.reg _ (by decide)).trans len) id.small.2
  obtain ⟨g,b,le,hb,kb,eb⟩ := top.machine.walk path l
  have ready := top.move fq hb kb
  rw [eb]
  exact ready.active.syntaxError Control.Repair.correction pending (by unfold budget at enough;omega)

end

/-! One or more declarations, including the empty declaration after a trailing comma. -/

section
open Expression.Symbols

variable {target ret : Int64} {ptr : Nat} {ctx : Symbols.Context {} dst ret}
  {done : Action.Done Binding} {zs : Code} {letter : Fin 26} {cs : List Char}

verify_text L.dimension .. L.dimension_24

def Loop (P : Invariant) (steps : List Nat) : Prop :=
  ∀ {w shadow env r loc lines last n xs s m gas pending},
    Focus w env shadow r loc lines last n xs textpc%L.dimension_4 s m →
    (args xs).length ≤ steps.length → budget {} xs+3 ≤ gas →
    Matches (Related P) (run w pending loc lines (rest xs) steps env (args xs))
      (Console.cycle .terminal gas (.running none m))

theorem next (ih : Loop P steps) (len : (args zs).length ≤ steps.length+1) :
    Next P w shadow r loc lines last zs pending steps := by
  intro env ys n s m gas binding used h low
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,_,hf,eq⟩ := h.test 44 textpc%L.dimension textpc%L.dimension_24
    (textstep%L.dimension_16 _) (fun a => textstep%L.dimension_20 a) j
  rw [eq,←used.next]
  by_cases comma : head ys = 44
  · rw [ite_eq_left comma] at hf
    obtain ⟨ts,rfl⟩ : ∃ ts, ys = .char ',' :: ts := Control.Path.symbol hf.input.toTail.toTokens comma
    obtain ⟨input,ate,first⟩ := hf.input.punct (by decide)
    have price := Calls.price {} hf.input ate
    obtain ⟨i,rfl⟩ := splitGas j (skipCost ts)
    obtain ⟨b,d,_,ha,path⟩ := hf.advance input ate (dst:=textpc%L.dimension_4)
      (textstep%L.dimension _) i
    rw [path,first,restOfList,←ate.next,←trimmed h.input.toTail.toTokens.tail]
    exact ih ha (by have := used.shorter;have := ate.shorter;omega) (by omega)
  rw [ite_eq_right comma] at hf
  have no : ¬∃ ts, args ys = .char ',' :: ts := mt (h.input.toTail.toTokens.begins 44).mpr comma
  unfold restOfList
  split
  · rename_i eq;exact (no ⟨_,eq⟩).elim
  obtain ⟨i,rfl⟩ := splitGas j 1
  obtain ⟨b,ha,_,path⟩ := hf.active.advance (rs:=[]) .refl (textstep%L.dimension_24 _) i
  rw [path]
  exact finishStatement hf.ok hf.input.toTail hf.input.aligned hf.source ha hf.cursor pending (by unfold budget at low;omega)

theorem correctLoop (steps : List Nat) : Loop P steps := by
  induction steps
  all_goals
    intro w shadow env r loc lines last n xs s m gas pending h len low
    obtain ⟨j,rfl⟩ := splitGas gas 3
    obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.dimension_4 _) (j+2)
    obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.dimension_8 _) (j+1)
    obtain ⟨u,hu,ku,eu⟩ := hb.step (textstep%L.dimension_12 _) j
    let t := ((s.put .X3 1).put .X6 64000).put .X30 textpc%L.dimension_16
    have fr : Frame s t [.X3,.X6,.X30] := by unfold t;keep_registers
    have ready := (h.move fr hu (ka.trans (kb.trans ku))).top (by simp [t,get_put])
    rw [ea,eb,eu]
  case nil =>
    have empty : args xs = [] := List.length_eq_zero_iff.mp (by simpa using len)
    have del := (Control.Path.empty h.input.toTail.toTokens).mp empty
    have bad : ¬ Defaults.alpha (head xs) := by
      rcases del with eq|eq|eq <;> rw [eq] <;> decide
    rw [run,loop,List.forIn_nil,Action.bind,Action.pure]
    exact badLookup ready bad (by unfold budget at low;omega)
  case cons i steps ih =>
    rw [one]
    exact Evaluation.lookup ready (dim:=true) (ret:=textpc%L.dimension_16)
      (by simp [t,get_put,flag]) (by simp [CPU.returnPC,t,get_put];rfl)
      (by omega) (afterName (next ih len))

end

/-! The DIM command in direct and stored programs. -/

theorem spec (cmd : Command w env) (start : normalized cmd.row = mark 162 :: xs)
    (a : Tokens xs) : cmd.spec = run w cmd.pending cmd.loc cmd.following
      (rest (spaces xs)) (List.range' 0 (args (spaces xs)).length) env (args (spaces xs)) := by
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body =
    Statement.spelling "DIM" ++ unpack xs at parsed
  have name := Statement.spelled (ds := "DIM".toList) (by decide)
    (Statement.identifier_edge start (by decide)).split
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  have split : Spec.Parser.splitStatement (Statement.spelling "DIM" ++ unpack xs) =
      (Statement.spelling "DIM" ++ (splitArgs (unpack xs)).1,(splitArgs (unpack xs)).2) := rfl
  rw [split,run,args,rest,←a.source,split_spaces]
  dsimp only
  change Spec.identifier (Statement.spelling "DIM" ++ (splitArgs (unpack xs)).1) =
    ("DIM",(splitArgs (unpack xs)).1) at name
  simp only [name]
  rw [←setup]
  rfl

theorem correct (cmd : Command w env)
    (start : handler (body cmd.row) = .dim)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following textpc%L.dimension s m)
    (cur : Cursor last (body cmd.row) s) (scratch : Count m.data 0) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,first,tokens,aligned⟩ := Control.markerStart cmd.ok start 162
  rw [spec cmd first tokens]
  rw [Statement.physical cmd.ok,first] at cur
  have full := Tail.start cmd.ok
  rw [first] at full
  have shape : Shape .code (Statement.spelling "DIM" ++ unpack xs) := full.shape
  have tail : Tail cmd.row xs := full.drop shape.step.step.step
  have input : Input cmd.row (spaces xs) := ⟨tail.spaced,aligned.spaces,space_free _⟩
  have cost := skipBound tail
  unfold Statement.reserve at enough
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨t,u,h,eq⟩ := Focus.beginArgs cmd.ok input tokens src a (b:=162) cur scratch
    (dst:=textpc%L.dimension_4) (textstep%L.dimension _) j
  rw [eq]
  exact correctLoop _ h (by simp) (by have := Evaluation.bound input;omega)

theorem direct (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .dim) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq correct

theorem stored (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .dim) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq correct

end GWBasic.Proofs.Text.Dimension
