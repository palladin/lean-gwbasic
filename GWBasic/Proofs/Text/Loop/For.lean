import GWBasic.Proofs.Text.Loop.SaveStart
import GWBasic.Proofs.Text.Scalar.Call
import GWBasic.Proofs.Text.Scalar.Invalid
import GWBasic.Proofs.Text.Statement.Handler

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active)
open Entry (Frame get_put compared compared_eq splitGas)
open Entry.Flow (packed head size)
open Entry.Flow.Loop (At)
open Entry.Flow.Stack (base)
open Entry.Flow.Assignment (name)
open Entry.Packed (Holds)
open Entry.Scan.Extended.Conversion (startSite)
open Statement (Fragment)
open Expression (Input args rest budget)
open Expression.Temps (skipCost)
open Evaluation (Focus)
open Spec (Code spaces Value NumericType)
open Spec.Session (lift perform)
open Kraken.AArch64 (MachineState)

variable {w shadow : Spec.Workspace} {env e : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n depth : Nat} {pc dst : Int64} {r : Fragment}
  {xs ys raw : Code} {i : Fin 26} {kind : NumericType} {P : Invariant} {pending : Spec.Pending}
  {start bound v : Value}

/-! Evaluate the start expression before rejecting double counters. A valid scalar is converted before the TO test. -/

theorem startOperand (h : Focus w env shadow r loc lines stop n xs textpc%L.forLoop_36 s m)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s v)
    (pending : Spec.Pending) (enough : budget {} xs+3599416 ≤ gas) :
    Matches (Related P) (startValue w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length
      env (env.state w pending) (.num v,args xs)) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 9
  obtain ⟨g,t,u,low,fr,last,target,eq⟩ :=
    widthOf h dest (dst:=textpc%L.forLoop_40) (textstep%L.forLoop_36 _) j
  obtain ⟨k,rfl⟩ := splitGas g 2
  let a := compared t .X8 8
  obtain ⟨b,hb,kb,eb⟩ := last.machine.step (textstep%L.forLoop_40 _) (k+1)
  obtain ⟨c,hc,kc,ec⟩ := hb.step (textstep%L.forLoop_44 _) k
  have cmp : a.equal = true ↔ kind = .double := by
    rw [show a.equal = (t.get .X8 == 8) from rfl,target]
    cases kind <;> decide
  have fc : Frame s a [.X30,.X8] := fr.cmp
  have ready := last.move (rs:=[]) Frame.refl.cmp hc (kb.trans kc)
  rw [eq,eb,ec,startValue]
  change Matches _ (if kind = .double then _ else _) _
  change Focus _ _ _ _ _ _ _ _ _ (if a.equal then _ else _) _ _ at ready
  simp only [cmp] at ready
  by_cases double : kind = .double
  · rw [ite_eq_left double] at ready ⊢
    exact ready.active.fail Control.Repair.correction .typeMismatch pending (by omega)
  rw [ite_eq_right double] at ready ⊢
  apply coerce startSite ready (val.frame fc) target pending
    (afterStart w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length (args xs))
    (need:=budget {} xs+3599002) (by omega) (by omega)
  intro e l o z count entry stack _ reg held typed left
  rw [←stack]
  exact saveStart entry double (reg.trans ((fc.reg _ (by decide)).trans dest)) held typed pending left

theorem readStart (h : Focus w env shadow r loc lines stop n xs textpc%L.forLoop_24 s m)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (trim : spaces raw = args xs)
    (pending : Spec.Pending) (enough : budget {} xs+3600000+67 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w raw)
      (startValue w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length))
      (Console.cycle .terminal gas (.running none m)) := by
  apply Evaluation.atomWithCredit 3600000 h pending _ trim (dst:=textpc%L.forLoop_28) (textstep%L.forLoop_24 _) enough
  intro e ys t u count d g used top result pay
  have ready := Evaluation.focus top
  have low := (top.saved.history _ _ rfl).2.low (h.machine.rep.state.data.pc s.pc)
  have depth := depthEq h.active ready.active low
  have pos := (top.saved.reg _ rfl).trans dest
  change 2328135+3600000+500000*(args ys).length+5*size ys ≤ g+41 at pay
  obtain ⟨j,rfl⟩ := splitGas g 2
  obtain ⟨a,b,fr,last,eq⟩ := operand ready result.result (next:=textpc%L.forLoop_36)
    (textstep%L.forLoop_28 _) (fun a => textstep%L.forLoop_32 a) j
  rw [eq,←used.next,←depth]
  cases result.result with
  | str tag slot =>
    rw [startValue]
    split <;> exact last.active.fail Control.Repair.correction .typeMismatch pending (by omega)
  | num held =>
    exact startOperand last ((fr.reg _ (by decide)).trans pos) (held.frame fr) pending (by simp only [budget];omega)

/-! The counter must be followed by an equals sign. Reading its name and the equals sign leaves at most 252 source tokens after FOR. -/

section
open Control (SourceAt)
open Expression.Temps (Kept Count)
open Statement (Cursor)
open Entry.Store.Extended (CodeOK)

theorem badHeader {p : Spec.Cursor}
    (no : ∀ v ts, Spec.variable? xs ≠ some (v,.char '=' :: ts)) :
    header env w pending p xs = lift env (Spec.report .terminal (env.state w pending) p.line .syntaxError) := by
  rw [header,Spec.Session.bounds]
  split
  · rename_i v ts eq
    exact False.elim (no _ _ eq)
  · rfl

theorem rhs (ok : CodeOK r.encoded.body)
    (h : Active w env shadow loc lines textpc%L.forLoop_20 s m)
    (src : SourceAt w shadow r s loc lines stop) (cur : Cursor stop (packed (.char '=' :: ys)) s)
    (count : Count m.data 0) (parsed : Scalar.Parsed r xs (.char '=' :: ys) i kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (len : (args xs).length ≤ 254)
    (pending : Spec.Pending) (enough : 131950000 ≤ gas) :
    Matches (Related P) (header env w pending ⟨loc,rest xs,lines⟩ (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨input,used,hi⟩ := parsed.punct (by decide)
  have read := parsed.read
  rw [hi] at read
  have machine : Expression.Temps.At 0 textpc%L.forLoop_20 s m := ⟨h.here.rep,Expression.Temps.Area.live h count⟩
  have cost := Evaluation.skipNext parsed.tail
  obtain ⟨g,rfl⟩ := splitGas gas (skipCost ys)
  obtain ⟨t,u,fr,last,c,upper,eq⟩ := machine.next parsed.tail.toTokens.tail (b:=61) cur
    (dst:=textpc%L.forLoop_24) (textstep%L.forLoop_20 _) g
  have short := used.shorter
  have len' := parsed.used.shorter
  have ready : Focus w env shadow r loc lines stop 0 (spaces ys) textpc%L.forLoop_24 t u :=
    ⟨ok,input,src.keep fr,(Kept.upper (n:=0) upper).active fr h last,c,last.area.count,by omega⟩
  rw [eq,headerEq _ read,←parsed.used.next,←used.next]
  exact readStart ready ((fr.reg _ (by decide)).trans dest) (Expression.trimmed parsed.tail.toTokens.tail).symm
    pending (by have := input.bytes;change 2328135+0+500000*(args (spaces ys)).length+5*size (spaces ys)+3600000+67 ≤ g;omega)

theorem afterName (ok : CodeOK r.encoded.body)
    (h : Active w env shadow loc lines textpc%L.forLoop_8 s m)
    (src : SourceAt w shadow r s loc lines stop) (cur : Cursor stop (packed ys) s)
    (count : Count m.data 0) (parsed : Scalar.Parsed r xs ys i kind)
    (dest : s.get .X19 = .ofNat 64 (slot i kind)) (len : (args xs).length ≤ 254)
    (pending : Spec.Pending) (enough : 131950003 ≤ gas) :
    Matches (Related P) (header env w pending ⟨loc,rest xs,lines⟩ (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  let t := compared (s.put .X2 (s.get .X19)) .X1 61
  have machine : Expression.Temps.At 0 textpc%L.forLoop_8 s m := ⟨h.here.rep,Expression.Temps.Area.live h count⟩
  have fr : Frame s t [.X2] := (Frame.refl.put (by decide)).cmp
  have pos : t.get .X2 = .ofNat 64 (slot i kind) := by simp [t,Entry.get_compared,get_put,dest]
  have cmp : t.equal = true ↔ head ys = 61 := by
    simp only [t,compared_eq,get_put,reduceCtorEq,ite_false,cur.head,beq_iff_eq]
    exact Entry.Scan.byte_eq (v:=61)
  obtain ⟨k,rfl⟩ := splitGas gas 3
  have path := steps% L.forLoop_8 .. L.forLoop_16 from s
  obtain ⟨g,u,low,last,kept,eq⟩ := machine.walk path k
  have ready := (Kept.upper (n:=0) kept).active fr h last
  rw [eq]
  change Active _ _ _ _ _ (if !t.equal then textpc%L.syntax else textpc%L.forLoop_20) t u at ready
  by_cases found : head ys = 61
  · rw [ite_eq_right (by rw [cmp.mpr found];decide)] at ready
    obtain ⟨ts,rfl⟩ : ∃ ts, ys = .char '=' :: ts := Control.Path.symbol parsed.tail.toTokens found
    exact rhs ok ready (src.keep fr) (Control.Reference.keep cur fr) last.area.count parsed pos len pending (by omega)
  rw [ite_eq_left (by rw [Bool.eq_false_iff.mpr (mt cmp.mp found)];decide)] at ready
  rw [badHeader]
  · exact ready.syntaxError Control.Repair.correction pending (by omega)
  intro v ts eq
  rw [parsed.read] at eq
  exact found ((parsed.tail.toTokens.begins 61).mpr ⟨ts,(Prod.mk.inj (Option.some.inj eq)).2⟩)

theorem readHeader (h : Focus w env shadow r loc lines stop 0 xs textpc%L.forLoop_4 s m)
    (len : (args xs).length ≤ 254) (pending : Spec.Pending) (enough : 131960000 ≤ gas) :
    Matches (Related P) (header env w pending ⟨loc,rest xs,lines⟩ (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  by_cases letter : Defaults.alpha (head xs)
  · obtain ⟨k,t,ys,i,kind,le,fr,cur,parsed,pos,_,path⟩ := Scalar.read h.input h.cursor letter
      (pc:=textpc%L.forLoop_4) (dst:=textpc%L.forLoop_8) (textstep%L.forLoop_4 _)
    have := h.input.bytes
    obtain ⟨g,rfl⟩ := splitGas gas k
    obtain ⟨u,last,kept,eq⟩ := h.machine.path path g
    rw [eq]
    exact afterName h.ok ((Kept.upper (n:=0) kept).active fr h.active last) (h.source.keep fr) cur
      last.area.count parsed pos len pending (by omega)
  obtain ⟨g,t,u,left,last,_,eq⟩ := Scalar.badName h.active h.cursor letter
    (dst:=textpc%L.forLoop_8) (textstep%L.forLoop_4 _) (need:=2000000) (gas:=gas) (by omega)
  rw [eq,badHeader]
  · exact last.syntaxError Control.Repair.correction pending left
  exact fun v ts read => (Scalar.invalid h.input letter read).2 '=' (by simp) ts rfl

end

/-! The direct and stored FOR handlers share a single interpreter path from the command byte through loop entry. -/

open Record (unpack)
open Statement (Command body handler normalized Cursor)
open Control (SourceAt Tail)
open Expression.Temps (Count)

private theorem headerLength (cmd : Command w env) (start : normalized cmd.row = .keyword .forLoop :: xs) :
    (args (spaces xs)).length ≤ 254 := by
  have full := Tail.start cmd.ok
  rw [start] at full
  have begins : Screen.Begins (.keyword .forLoop :: xs) := start ▸ cmd.row.begins.skip
  have input : Input cmd.row (.keyword .forLoop :: xs) :=
    ⟨full,begins.resolve_right (by simp),by simp⟩
  have bound := input.length
  have shorter := (consumedKey full.toTokens).shorter
  omega

theorem forCommand (cmd : Command w env) (eq : handler (body cmd.row) = .forLoop)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following stop)
    (h : Active w env shadow cmd.loc cmd.following textpc%L.forLoop s m)
    (cur : Cursor stop (body cmd.row) s) (scratch : Count m.data 0)
    (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,start,a⟩ := Control.starts (k:=.forLoop) cmd.ok eq
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword .forLoop :: unpack xs at parsed
  have split : Spec.Parser.splitStatement (.keyword .forLoop :: unpack xs) =
      (.keyword .forLoop :: args xs,rest xs) := rfl
  rw [Command.spec]
  delta Spec.Session.dispatch
  dsimp only
  rw [parsed,split]
  change Matches _ (header env w cmd.pending ⟨cmd.loc,rest xs,cmd.following⟩ (spaces (args xs))) _
  rw [←Expression.trimmed a,←Expression.sameRest a]
  rw [Statement.physical cmd.ok,start] at cur
  have input := Expression.keyword cmd.ok start
  have full := Tail.start cmd.ok
  rw [start] at full
  have cost := Evaluation.skipNext full
  unfold Statement.reserve at enough
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨t,u,first,run⟩ := Focus.beginArgs cmd.ok input a src h (b:=keywordByte .forLoop) cur scratch
    (dst:=textpc%L.forLoop_4) (textstep%L.forLoop _) j
  rw [run]
  exact readHeader first (headerLength cmd start) cmd.pending (by omega)

theorem directFor (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .forLoop) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq forCommand

theorem storedFor (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .forLoop) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq forCommand

end GWBasic.Proofs.Text.Loop
