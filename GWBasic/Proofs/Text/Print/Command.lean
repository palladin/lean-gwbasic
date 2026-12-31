import GWBasic.Proofs.Text.Print.Special
import GWBasic.Proofs.Text.Print.Separator
import GWBasic.Proofs.Text.Print.End
import GWBasic.Proofs.Text.Loop.Keyword
import GWBasic.Proofs.Text.Statement.Handler

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame splitGas)
open Control.Path (exec more)
open Kraken.AArch64 (MachineState MachineData)
open Spec.Session (perform)
open Evaluation (Focus)
open Spec (Code Datum spaces)
open Statement (Fragment)
open Entry.Flow (head packed size)
open Expression (args rest Input)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64} {b : UInt8}
  {d : MachineData} {q : Word} {c : Char} {loc : Option Nat} {k : Action.Done Unit}
  {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line} {stop : Nat} {xs : Code}
  {r : Fragment} {P : Invariant} {pending : Spec.Pending} {steps : List Nat} {trailing : Bool}
  {v : Datum}

/-! Compare separators against the packed stream, then select the matching branch of the specification's item function. -/

private theorem other (notEmpty : xs ≠ []) (semi : ¬∃ ts, xs = .char ';'::ts)
    (comma : ¬∃ ts, xs = .char ','::ts) :
    perform .terminal (env.state w pending) loc env (item w env.width i (none,xs,trailing))
      (next w env.width steps loc k) =
    perform .terminal (env.state w pending) loc env (content w env.width xs) (next w env.width steps loc k) := by
  cases xs with
  | nil => contradiction
  | cons t ts =>
    cases t with
    | char d =>
      have s : d ≠ ';' := fun eq => semi ⟨ts,by rw [eq]⟩
      have c : d ≠ ',' := fun eq => comma ⟨ts,by rw [eq]⟩
      simp only [item,beq_iff_eq,Bool.or_eq_true,s,c,or_self,ite_false]
    | _ => rfl

theorem dispatch (numbers : Numbers) (fmt : Formatted P) (ih : ListOK P steps)
    (h : Focus w env shadow r loc lines stop n xs textpc%L.item s m)
    (nonempty : args xs ≠ []) (fit : (args xs).length ≤ steps.length + 1) (enough : cost xs ≤ gas+7) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (loop w env.width (i::steps) (args xs) trailing) (Evaluation.resume loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  have := base (xs:=xs)
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,_,last,eq⟩ := h.test 59 textpc%L.separator textpc%L.item_8
    (textstep%L.item _) (fun a => textstep%L.item_4 a) j
  rw [eq,step]
  by_cases semi : head xs = 59
  · rw [ite_eq_left semi] at last
    exact semicolon ih last semi fit (by omega)
  rw [ite_eq_right semi] at last
  obtain ⟨l,rfl⟩ := splitGas j 2
  obtain ⟨z,m',_,ready,run⟩ := last.test 44 textpc%L.comma textpc%L.item_16
    (textstep%L.item_8 _) (fun a => textstep%L.item_12 a) l
  rw [run]
  by_cases zone : head xs = 44
  · rw [ite_eq_left zone] at ready
    exact comma ih ready zone fit (by omega)
  rw [ite_eq_right zone] at ready
  have a := h.input.toTail.toTokens
  rw [other nonempty (mt (a.begins 59).mpr semi) (mt (a.begins 44).mpr zone)]
  exact special numbers fmt ih ready fit (by omega)

/-! Both item boundaries test for end of line, apostrophe or colon. Only a list ending with a value, or PRINT with no arguments, takes the newline path. -/

section
open Entry.Test (Case Checks)
open Statement (delimiter)
open Expression (Path)

verify_text L.printFirst .. L.printFirst_20
verify_text L.nextItem .. L.nextItem_24

private def tests (dst : Int64) : List Case := [⟨.eq,0,dst⟩,⟨.eq,39,dst⟩,⟨.eq,58,dst⟩]

private theorem checks : Checks exec .X1 textpc%L.item textpc%L.printFirst (tests textpc%L.printEol) := by
  text_chain L.printFirst to L.item

private theorem nextChecks : Checks exec .X1 textpc%L.nextItem_24 textpc%L.nextItem (tests textpc%L.afterStatement) := by
  text_chain L.nextItem to L.nextItem_24

private theorem decision (pc dst : Int64) (b : UInt8) :
    Entry.Test.select pc (CPU.widen b) (tests dst) = if delimiter b then dst else pc := by
  simp only [tests,Entry.Test.select,delimiter]
  by_cases z : b = 0
  · subst b;rfl
  by_cases q : b = 39
  · subst b;rfl
  by_cases c : b = 58
  · subst b;rfl
  have nz : CPU.widen b ≠ 0#64 := mt (Entry.Scan.byte_eq (v:=0)).mp z
  have nq : CPU.widen b ≠ 39#64 := mt (Entry.Scan.byte_eq (v:=39)).mp q
  have nc : CPU.widen b ≠ 58#64 := mt (Entry.Scan.byte_eq (v:=58)).mp c
  simp [Entry.Test.Case.holds,nz,nq,nc,z,q,c]

def route (trailing : Bool) (xs : Code) : Int64 :=
  if args xs = [] then (if trailing then textpc%L.afterStatement else textpc%L.printEol)
  else textpc%L.item

theorem boundary (h : Focus w env shadow r loc lines stop n xs (itemPC trailing) s m) :
    ∃ t, Frame s t [] ∧ Path 7 (itemPC trailing) s (route trailing xs) t := by
  have done : args xs = [] ↔ delimiter (head xs) := Control.Path.empty h.input.toTail.toTokens
  cases trailing with
  | false =>
    obtain ⟨t,fr,path⟩ := Path.test checks s
    rw [h.cursor.head,decision] at path
    simp only [route,done]
    exact ⟨t,fr,path.extend (by decide)⟩
  | true =>
    obtain ⟨t,fr,path⟩ := Path.test nextChecks s
    rw [h.cursor.head,decision] at path
    simp only [route,done]
    refine ⟨t,fr,?_⟩
    change Path 6 _ _ (if delimiter (head xs) then textpc%L.afterStatement else textpc%L.nextItem_24) _ at path
    by_cases test : delimiter (head xs)
    · rw [ite_eq_left test] at path ⊢
      exact path.extend (by decide)
    rw [ite_eq_right test] at path ⊢
    exact path.add (.step (textstep%L.nextItem_24 t))

theorem listOK (numbers : Numbers) (fmt : Formatted P) (steps : List Nat) : ListOK P steps := by
  induction steps with
  | _ =>
    intro w env shadow r loc lines stop n xs s m gas trailing h fit pending enough
    have := base (xs:=xs)
    obtain ⟨j,rfl⟩ := splitGas gas 7
    obtain ⟨t,fr,path⟩ := boundary h
    obtain ⟨g,u,low,last,k,eq⟩ := h.machine.walk path j
    have ready := h.move fr last k
    rw [eq]
    by_cases done : args xs = []
    · rw [route,ite_eq_left done] at ready
      rw [done,empty]
      cases trailing with
      | true => exact after ready done (by omega)
      | false =>
        apply printed ready (by omega)
        intro t u i final gas
        exact after final done gas
    rw [route,ite_eq_right done] at ready
    first
    | exact False.elim (done (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero fit)))
    | exact dispatch numbers fmt (by assumption) ready done fit (by omega)

end

/-! The direct and stored PRINT handlers share the item loop. Its initial fuel covers at most 254 argument tokens after the keyword. -/

open Control (Active SourceAt Tail)
open Record (unpack)
open Statement (Command body handler normalized Cursor)
open Expression.Temps (Count)

private theorem printLength (cmd : Command w env) (start : normalized cmd.row = .keyword .print :: xs) :
    (args (spaces xs)).length ≤ 254 := by
  have full := Tail.start cmd.ok
  rw [start] at full
  have begins : Screen.Begins (.keyword .print :: xs) := start ▸ cmd.row.begins.skip
  have input : Input cmd.row (.keyword .print :: xs) :=
    ⟨full,begins.resolve_right (by simp),by simp⟩
  have bound := input.length
  have shorter := (Loop.consumedKey full.toTokens).shorter
  omega

theorem command (numbers : Numbers) (fmt : Formatted P) (cmd : Command w env) (eq : handler (body cmd.row) = .print)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following stop)
    (h : Active w env shadow cmd.loc cmd.following textpc%L.print s m)
    (cur : Cursor stop (body cmd.row) s) (scratch : Count m.data 0)
    (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,start,a⟩ := Control.starts (k:=.print) cmd.ok eq
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword .print :: unpack xs at parsed
  have split : Spec.Parser.splitStatement (.keyword .print :: unpack xs) =
      (.keyword .print :: args xs,rest xs) := rfl
  rw [Command.spec]
  delta Spec.Session.dispatch
  dsimp only
  rw [parsed,split]
  change Matches _ (perform .terminal (env.state w cmd.pending) cmd.loc env
    (Spec.Text.print .terminal w (spaces (args xs))) (Evaluation.resume cmd.loc cmd.following (rest xs))) _
  rw [←Expression.trimmed a,←Expression.sameRest a]
  rw [Statement.physical cmd.ok,start] at cur
  have input := Expression.keyword cmd.ok start
  have full := Tail.start cmd.ok
  rw [start] at full
  have limit := Evaluation.skipNext full
  unfold Statement.reserve at enough
  obtain ⟨j,rfl⟩ := splitGas gas 7655
  obtain ⟨g,t,u,low,ready,run⟩ := skip first cmd.ok src h scratch (b:=keywordByte .print) cur a
    limit input (by simpa using input.length) j
  rw [run,setup]
  apply listOK numbers fmt _ false ready (by simp)
  have := printLength cmd start
  have := input.bytes
  change 2328135+0+500000*(args (spaces xs)).length+5*size (spaces xs)+10000*(args (spaces xs)).length+10000 ≤ g
  omega

theorem direct (numbers : Numbers) (fmt : Formatted P) (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .print) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq (command numbers fmt)

theorem stored (numbers : Numbers) (fmt : Formatted P) (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .print) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq (command numbers fmt)

end GWBasic.Proofs.Text.Print
