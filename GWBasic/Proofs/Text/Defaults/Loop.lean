import GWBasic.Proofs.Text.Defaults.Parse
import GWBasic.Proofs.Text.Control.Completion
import GWBasic.Proofs.Text.Control.Step

/-! The recursive DEFDBL parser and the assembly loop agree on every
list of ranges. Each comma consumes one more argument token, while
the code after a statement separator is kept for the next step. -/

namespace GWBasic.Proofs.Text.Defaults

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Screen (Aligned Edge)
open Spec.Session (typeLetter typeRange)
open Interactive.Entry.Flow (split_cons head_cons)

variable {i j need n : Nat} {b : UInt8} {c : Char}

open Interactive.Entry.Store.Extended (CodeOK)
open Spec.Session (perform defineDoubles lift setDoubles)
open Spec (advance report)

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


end GWBasic.Proofs.Text.Defaults
