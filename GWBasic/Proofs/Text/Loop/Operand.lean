import GWBasic.Proofs.Text.Loop.Fields
import GWBasic.Proofs.Text.Evaluation.Atom
import GWBasic.Proofs.Text.Evaluation.Check
import GWBasic.Proofs.Text.Loop.LimitSite
import GWBasic.Proofs.Text.Loop.StepSite
import GWBasic.Proofs.Text.Expression.Scanned

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Entry (Frame compared compared_eq located splitGas)
open Entry.Flow.Stack (base)
open Statement (Cursor Fragment)
open Control.Path (exec more)
open Spec (Code Value NumericType Datum Variable)
open Spec.Session (lift perform invalidCounter)
open Kraken.AArch64 (MachineState)
open Entry.Flow.Loop (At)
open Entry.Packed (Holds width)
open Entry.Scan.Extended (region)
open Evaluation (Focus)
open Expression (Success Returned)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64} {r : Fragment}
  {xs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8} {P : Invariant} {p exit : Spec.Cursor}
  {pending : Spec.Pending} {v : Value} {start bound stride : Value} {raw tail after : Code}
  {depth need : Nat} {d : Datum}

/-! Expose the continuations of Session.bounds. These are the three expression calls and their error and conversion order. -/

def numberAt (loc : Option Nat) (kind : NumericType) (k : Action.Done Value)
    (env : Spec.Environment) (st : Spec.State) (d : Datum) :=
  perform .terminal st loc env d.number fun e s v =>
    perform .terminal s loc e (Spec.Action.liftEval (v.coerceTo kind)) k

def afterStep (p : Spec.Cursor) (var : Variable) (start bound : Value) (after : Code) : Action.Done Value :=
  fun e st stride =>
    if after = [] then lift e (Spec.enterLoop .terminal st p ⟨var,start,bound,stride⟩ invalidCounter)
    else lift e (Spec.report .terminal st p.line .syntaxError)

def stepValue (p : Spec.Cursor) (var : Variable) (start bound : Value) : Success :=
  fun e st pair => numberAt p.line var.kind (afterStep p var start bound pair.2) e st pair.1

def afterLimit (w : Spec.Workspace) (p : Spec.Cursor) (var : Variable)
    (depth : Nat) (start : Value) (after : Code) : Action.Done Value :=
  fun e st bound =>
    if depth < Spec.frameLimit then
      match after with
      | [] => stepValue p var start bound e st (.int 1,[])
      | .keyword .stride :: step =>
        perform .terminal st p.line e (Spec.Expression.read w step) (stepValue p var start bound)
      | _ => lift e (Spec.report .terminal st p.line .syntaxError)
    else lift e (Spec.report .terminal st p.line .memory)

def limitValue (w : Spec.Workspace) (p : Spec.Cursor) (var : Variable) (depth : Nat) (start : Value) : Success :=
  fun e st pair => numberAt p.line var.kind (afterLimit w p var depth start pair.2) e st pair.1

def afterStart (w : Spec.Workspace) (p : Spec.Cursor) (var : Variable) (depth : Nat)
    (after : Code) : Action.Done Value :=
  fun e st start =>
    match after with
    | .keyword .to :: more =>
      perform .terminal st p.line e (Spec.Expression.read w more) (limitValue w p var depth start)
    | _ => lift e (Spec.report .terminal st p.line .syntaxError)

def startValue (w : Spec.Workspace) (p : Spec.Cursor) (var : Variable) (depth : Nat) : Success :=
  fun e st pair =>
    if var.kind = .double then lift e (Spec.report .terminal st p.line .typeMismatch)
    else numberAt p.line var.kind (afterStart w p var depth pair.2) e st pair.1

def header (env : Runtime) (w : Spec.Workspace) (pending : Spec.Pending) (p : Spec.Cursor) (xs : Code) :=
  perform .terminal (env.state w pending) p.line env (Spec.Session.bounds (env.state w pending) xs)
    (fun e st h => lift e (Spec.enterLoop .terminal st p h invalidCounter))

theorem headerEq (var : Variable) (eq : Spec.variable? xs = some (var,.char '='::raw)) :
    header env w pending p xs = perform .terminal (env.state w pending) p.line env
      (Spec.Expression.read w raw) (startValue w p var env.stack.length) := by
  rw [header,Spec.Session.bounds,eq]
  split
  case h_2 => rename_i no;exact (no _ _ rfl).elim
  rename_i nm rhs matchEq
  cases matchEq
  rw [Action.bind]
  congr 1
  funext e st pair
  obtain ⟨d,tail⟩ := pair
  dsimp only [startValue,numberAt]
  rw [Action.bind,Spec.Action.expect]
  by_cases double : var.kind = .double
  · rw [ite_eq_left double,double];rfl
  rw [ite_eq_right double]
  simp only [bne_iff_ne,ne_eq,double,not_false_eq_true,ite_true,Action.bind,Action.pure]

  congr 1
  funext e st x
  congr 1
  funext e st initial
  dsimp only [afterStart]
  split
  case h_2 =>
    rename_i no
    split
    · exact (no _ rfl).elim
    · rfl
  rw [Action.bind]
  congr 1
  funext e st value
  obtain ⟨limit,tokens⟩ := value
  simp only [Action.bind,limitValue,numberAt]
  congr 1
  funext e st x
  congr 1
  funext e st limit
  simp only [afterLimit,Spec.Action.expect,decide_eq_true_eq]
  by_cases space : env.stack.length < Spec.frameLimit
  · simp only [space,ite_true,Action.pure]
    split
    · simp only [Action.bind,Action.pure,stepValue,numberAt]
      rfl
    · rw [Action.bind]
      congr 1
      funext e st pair
      obtain ⟨d,more⟩ := pair
      simp only [Action.bind,stepValue,numberAt]
      congr 1
      funext e st x
      congr 1
      funext e st stride
      cases more <;> rfl
    · rename_i empty no
      split
      · exact (empty rfl).elim
      · exact (no _ rfl).elim
      · rfl
  simp only [space,ite_false]
  rfl

/-! Use the same conversion proof for the start, limit, and step. A warning resets the terminal column and continues with the saturated value. -/

section
open Entry.Scan.Extended.Conversion (Site)

variable {k : Action.Done Value}

def Converted (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (stop n : Nat) (xs : Code) (dst : Int64)
    (env : Runtime) (s : CPU.State) (kind : NumericType) (pending : Spec.Pending)
    (k : Action.Done Value) (need : Nat) : Prop :=
  ∀ {e t u v gas}, Focus w e shadow r loc lines stop n xs dst t u → e.stack = env.stack →
    t.mem = s.mem → t.get .X2 = s.get .X2 → Holds t v → v.kind = kind → need ≤ gas →
    Matches (Related P) (k e (e.state w pending) v) (Console.cycle .terminal gas (.running none u))

theorem coerce (site : Site pc dst) (h : Focus w env shadow r loc lines stop n xs pc s m)
    (held : Holds s v) (target : s.get .X8 = width kind)
    (pending : Spec.Pending) (k : Action.Done Value)
    (enough : need+403 ≤ gas) (base : 2000000 ≤ need)
    (cont : Converted P w shadow r loc lines stop n xs dst env s kind pending k need)
    (final : region.cut dst = true := by decide +kernel) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Action.liftEval (v.coerceTo kind)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 403
  obtain ⟨l,t,lo,out⟩ := site.run held target g
  generalize cv : v.coerceTo kind = result at out ⊢
  cases out with
  | @ok z fr val path =>
    obtain ⟨u,last,kept,eq⟩ := Expression.scanned h.machine path final
    have typed := coerced_kind (show outcome (v.coerceTo kind) = some z by rw [cv];rfl)
    rw [eq]
    exact cont (h.move fr last kept) rfl fr.mem (fr.reg _ (by decide)) val typed (by omega)
  | error fr path =>
    obtain ⟨u,last,kept,eq⟩ := Expression.scanned h.machine path
    rw [eq]
    exact (h.move fr last kept).active.fail Control.Repair.correction .overflow pending (by omega)
  | @warning z fr column val path =>
    unfold Spec.emit Entry.Scan.Extended.exec at path
    rw [Block.exit final l t] at path
    obtain ⟨u,rep,kept,_,same⟩ := Block.emits (region:=region) h.machine.rep path
    have last : Expression.Temps.At n dst t u := ⟨rep,h.machine.area.upper kept⟩
    have typed := coerced_kind (show outcome (v.coerceTo kind) = some z by rw [cv];rfl)
    rw [same,Spec.Action.liftEval,Action.bind,Action.write]
    exact Entry.output_match _ (cont (h.update fr last kept 0 (Nat.zero_le _) column)
      rfl fr.mem (fr.reg _ (by decide)) val typed (by omega))

end

/-! The numeric operand check precedes conversion. The destination survives the check and the width lookup. -/

variable {next : Int64}

verify_text L.forLoop .. L.forLoop_44
verify_text L.saveStart .. L.saveStart_32
verify_text L.saveLimit .. L.saveLimit_36
verify_text L.forStep .. L.forStep_12
verify_text L.strideValue .. L.strideValue
verify_text L.checkStride .. L.checkStride_20

def operandPC (next : Int64) : Datum → Int64
  | .num _ => next
  | .str _ => textpc%L.typeMismatch

theorem operand (h : Focus w env shadow r loc lines stop n xs pc s m)
    (val : Expression.Returned s m.data d)
    (cmp : Block.atInstruction pc s = .ok (.internal,located (pc+4) (compared s .X15 1)))
    (branch : ∀ a, Block.atInstruction (pc+4) a =
      .ok (.internal,located (if a.equal then textpc%L.typeMismatch else next) a))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (second : pc+4 ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Frame s t [] ∧ Focus w env shadow r loc lines stop n xs (operandPC next d) t u ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := compared s .X15 1
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step cmp (gas+1) plain
  obtain ⟨u,last,ku,eu⟩ := hb.step (branch t) gas second
  have eq : (if t.equal then (textpc%L.typeMismatch : Int64) else next) = operandPC next d := by
    cases val with
    | str tag _ => simp [t,compared_eq,tag,operandPC]
    | num held =>
      rw [ite_eq_right]
      · rfl
      simp only [t,compared_eq,held.width_eq]
      cases Spec.Value.kind _ <;> decide
  rw [eq] at last
  have fr : Frame s t [] := Frame.refl.cmp
  exact ⟨t,u,fr,h.move fr last (kb.trans ku),eb.trans eu⟩

theorem widthOf (h : Focus w env shadow r loc lines stop n xs pc s m)
    (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.counterWidth
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X30,.X8] ∧ Focus w env shadow r loc lines stop n xs dst t u ∧
      t.get .X8 = width kind ∧
      Console.cycle .terminal (gas+9) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨t,path,fr,target⟩ := Scalar.widthCall dest bl plain
  obtain ⟨g,u,low,last,kept,eq⟩ := h.machine.walk path gas
  exact ⟨g,t,u,low,fr,h.move fr last kept,target,eq⟩

end GWBasic.Proofs.Text.Loop
