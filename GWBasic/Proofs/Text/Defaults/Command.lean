import GWBasic.Proofs.Text.Defaults.Parse
import GWBasic.Proofs.Text.Control.Completion
import GWBasic.Proofs.Text.Control.Step
import GWBasic.Proofs.Text.Control.Marker
import GWBasic.Proofs.Text.Screen.KeySpec
import GWBasic.Proofs.Text.Statement.Handler

namespace GWBasic.Proofs.Text.Defaults

open Core AArch64 Interactive
open Control (Active Tail Tokens SourceAt Correction)
open Interactive.Entry (Frame splitGas)
open Kraken.AArch64 (MachineData MachineState)
open Interactive.Entry.Flow (Shape head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Spec (Code Token spaces)
open Record (unpack)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

/-! The recursive DEFDBL parser and the assembly loop agree on every
list of ranges. Each comma consumes one more argument token, while
the code after a statement separator is kept for the next step. -/

section
open Screen (Aligned)
open Spec.Session (typeRange perform defineDoubles lift setDoubles)
open Interactive.Entry.Store.Extended (CodeOK)
open Spec (advance report)

variable {i j n : Nat} {b : UInt8} {c : Char}

def action (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (n : Nat) (ts next : Code) :=
  perform .terminal (env.state w pending) loc env (defineDoubles.loop n ts)
    (fun e st _ => lift e (Spec.advance .terminal st ⟨loc,next,lines⟩))

variable {ts : Code}

theorem failed (pending : Spec.Pending) (n : Nat) (eq : spaces ts = args xs)
    (bad : typeRange (args xs) = none) :
    action w env pending loc lines n ts (rest xs) =
      lift env (report .terminal (env.state w pending) loc .syntaxError) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [action,defineDoubles.loop,eq,bad]
    rfl

theorem another (pending : Spec.Pending) (n : Nat) (eq : spaces ts = args xs)
    (ok : typeRange (args xs) = some (letter i,letter j,Token.char ',' :: args ys))
    (next : rest xs = rest (spaces ys)) :
    action w env pending loc lines (n+1) ts (rest xs) =
      action w (setRange env (letter i) (letter j)) pending loc lines n (args ys) (rest (spaces ys)) := by
  rw [action,defineDoubles.loop,eq,ok,next]
  rfl

theorem finished (pending : Spec.Pending) (n : Nat) (eq : spaces ts = args xs)
    (ok : typeRange (args xs) = some (letter i,letter j,args ys))
    (next : rest xs = rest ys) (tail : Tail r ys) (no : head ys ≠ 44) :
    action w env pending loc lines (n+1) ts (rest xs) =
      lift (setDoubles env (letter i) (letter j))
        (if args ys = [] then Spec.advance .terminal (env.state w pending) ⟨loc,rest ys,lines⟩
         else report .terminal (env.state w pending) loc .syntaxError) := by
  have ne : ∀ zs, args ys ≠ .char ',' :: zs := fun zs e => no ((tail.toTokens.begins 44).mpr ⟨zs,e⟩)
  rw [action,defineDoubles.loop,eq,ok,next]
  generalize args ys = ds at ne ⊢
  cases ds with
  | nil => rfl
  | cons d ds =>
    rw [ite_eq_right (by simp)]
    cases d with
    | char d =>
      have diff : d ≠ ',' := by intro eq;subst d;exact ne ds rfl
      simp only
      rfl
    | _ => rfl

theorem ranges (repair : Correction P) (ok : CodeOK r.encoded.body) (pending : Spec.Pending)
    (h : At w env shadow r loc lines last xs textpc%L.defineDouble_4 s m)
    (tail : Tail r xs) (align : Aligned xs) (budget : allowance xs ≤ gas)
    (n : Nat) (eq : spaces ts = args xs) (len : (args xs).length ≤ n) :
    Matches (Related P) (action w env pending loc lines n ts (rest xs))
      (Console.cycle .terminal gas (.running none m)) := by
  induction n generalizing xs env gas s m ts with
  | zero =>
    cases parse h tail align budget with
    | invalid bad enough err same =>
      rw [failed pending _ eq bad,same]
      exact err.syntaxError repair pending enough
    | success _ _ less => omega
  | succ n ih =>
    cases parse h tail align budget with
    | invalid bad enough err same =>
      rw [failed pending _ eq bad,same]
      exact err.syntaxError repair pending enough
    | @success ys i j g t u parsed next less tail' edge enough done same =>
      obtain ⟨k,rfl⟩ := splitGas g 2
      obtain ⟨v,b,check,path⟩ := comma done k
      rw [same,path]
      by_cases yes : head ys = 44
      · rw [ite_eq_left yes] at check
        obtain ⟨zs,start⟩ := Control.Path.symbol tail'.toTokens yes
        change ys = .char ',' :: zs at start
        subst ys
        have token := consumed tail' (by decide) (by decide) (by decide) (by decide)
        rw [token.high] at parsed
        obtain ⟨j,f,d,le,atNext,_,first⟩ := check.take token.tail
          (dst := textpc%L.defineDouble_4) (gas := k) (textstep%L.defineDouble v) (by omega)
        rw [another pending n eq parsed (next.trans token.next),first]
        have lt := token.less
        exact ih atNext token.tail.spaced (edge.punct (by decide)).spaces (by omega)
          (trim token.tail.toTokens).symm (by omega)
      · rw [ite_eq_right yes] at check
        obtain ⟨j,rfl⟩ := splitGas k 1
        obtain ⟨d,a,_,step⟩ := check.live.advance (rs := []) Frame.refl (textstep%L.defLetter_24 v) j
        rw [finished pending n eq parsed next tail' yes,step]
        have aligned : Statement.delimiter (head ys) → Aligned ys := by
          intro done
          rcases edge with ok | ⟨c,cs,rfl,word⟩
          · exact ok
          · have no : ∀ b : UInt8, Statement.delimiter b → ¬Spec.wordChar (Char.ofNat b.toNat) := by
              decide +kernel
            have bad := no c.toNat.toUInt8 done
            rw [Statement.char_code tail'.ok] at bad
            exact False.elim (bad word)
        exact Control.completeStatement (gas := j) repair ok tail' aligned check.src a check.cur pending
          (by unfold allowance at enough;omega)

end

/-! DEFDBL from both statement dispatchers. -/

open Screen (mark)

theorem spec (cmd : Command w env) (start : normalized cmd.row = mark 160 :: xs)
    (a : Tokens xs) : cmd.spec = action w env cmd.pending cmd.loc cmd.following
      (args (spaces xs)).length (args (spaces xs)) (rest (spaces xs)) := by
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body =
    Statement.spelling "DEFDBL" ++ unpack xs at parsed
  have name := Statement.spelled (ds := "DEFDBL".toList) (by decide)
    (Statement.identifier_edge start (by decide)).split
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  have split : Spec.Parser.splitStatement (Statement.spelling "DEFDBL" ++ unpack xs) =
      (Statement.spelling "DEFDBL" ++ (splitArgs (unpack xs)).1,(splitArgs (unpack xs)).2) := rfl
  rw [split,args,rest,←a.source,split_spaces]
  dsimp only
  change Spec.identifier (Statement.spelling "DEFDBL" ++ (splitArgs (unpack xs)).1) =
    ("DEFDBL",(splitArgs (unpack xs)).1) at name
  simp only [name]
  rfl

theorem correct (cmd : Command w env) (repair : Correction P)
    (start : handler (body cmd.row) = .doubles)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following textpc%L.defineDouble s m)
    (cur : Cursor last (body cmd.row) s) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,first,tokens,aligned⟩ := Control.markerStart cmd.ok start 160
  rw [spec cmd first tokens]
  rw [Statement.physical cmd.ok,first] at cur
  have full := Tail.start cmd.ok
  rw [first] at full
  have shape : Shape .code (Statement.spelling "DEFDBL" ++ unpack xs) := full.shape
  have tail : Tail cmd.row xs := full.drop shape.step.step.step.step.step.step
  have h : At w env shadow cmd.row cmd.loc cmd.following last (mark 160 :: xs)
      textpc%L.defineDouble s m := ⟨a,src,cur⟩
  have fit : allowance (mark 160 :: xs) ≤ gas + 10 := by
    have le := Nat.le_trans (size full) (Statement.code_bound cmd.row.origin)
    unfold allowance
    unfold Statement.reserve at enough
    omega
  obtain ⟨g,t,u,le,atLetter,_,path⟩ := h.take tail (dst := textpc%L.defineDouble_4)
    (textstep%L.defineDouble s) fit
  rw [path]
  exact ranges repair cmd.ok cmd.pending atLetter tail.spaced aligned.spaces
    (by omega) _ (Screen.trimAgain tokens) (Nat.le_refl _)

private theorem handles (repair : Correction P) : Statement.Handler.Correct .doubles P :=
  fun cmd eq src a cur _ => correct cmd repair eq src a cur

theorem direct (repair : Correction P) (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .doubles) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq (handles repair)

theorem stored (repair : Correction P) (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .doubles) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq (handles repair)

end GWBasic.Proofs.Text.Defaults
