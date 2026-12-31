import GWBasic.Proofs.Text.Expression.Next
import GWBasic.Proofs.Text.Expression.Consume
import GWBasic.Proofs.Text.Listing.Read
import GWBasic.Proofs.Text.Expression.Finish
import GWBasic.Proofs.Text.Expression.Select
import GWBasic.Proofs.Text.Expression.Invalid
import GWBasic.Proofs.Text.Expression.Literal
import GWBasic.Proofs.Text.Expression.Radix.Correct
import GWBasic.Proofs.Text.Expression.BadOperand
import GWBasic.Proofs.Text.Expression.Prefix
import GWBasic.Proofs.Text.Expression.Conversion

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Flow (packed head)
open Statement (Fragment Cursor delimiter)
open Control (Correction)
open Spec (Code spaces)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}

/-! Correctness of the INKEY$ primary at any expression depth.
Only the caller knows how to use a value or unwind its stack on error. -/

section
open Interactive.Entry.Flow (size)
open Temps
open Spec.Session (perform lift)
open Control.Path (nextRegs)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat} {n need : Nat}

abbrev keyRegs : List XReg := nextRegs ++ Temps.keyRegs

def KeyContinuation (P : Invariant) (w : Spec.Workspace) (env : Runtime)
    (pending : Spec.Pending) (_loc : Option Nat) (r : Fragment) (last n gas : Nat) (xs : Code)
    (s : CPU.State) (m : MachineState) (k : Success) : Prop :=
  ∀ {ys t u g} (v : Option UInt8), Input r ys → Consumed xs ys →
    Frame s t keyRegs → At (n+1) textpc%L.atomReady t u →
    Kept n m.data u.data → Cursor last (packed ys) t → Returned t u.data (.str (keyText v)) →
    (t.get .X17).toNat = n → gas + 5*size ys ≤ g →
    Matches (Related P) (k env (env.state w pending) (.str (keyText v),args ys))
      (Console.cycle .terminal g (.running none u))

def KeyError (P : Invariant) (w : Spec.Workspace) (env : Runtime)
    (pending : Spec.Pending) (loc : Option Nat) (n gas : Nat) (s : CPU.State) (m : MachineState) : Prop :=
  ∀ {t u g}, Frame s t nextRegs → At n textpc%L.syntax t u → CPU.PreservesUpper m.data u.data →
    gas ≤ g → Matches (Related P) (lift env (Spec.report .terminal (env.state w pending) loc .syntaxError))
      (Console.cycle .terminal g (.running none u))

theorem keyPrimary {fuel : Nat} (pending : Spec.Pending) (k : Success)
    (h : At n textpc%L.keyFunction s m) (small : n < 256)
    (slot : Mem.loadBytes m.data.dmem 65936 8 = some ((262144 : Word).toBytes 8))
    (input : Input r (key :: xs)) (cur : Cursor last (packed (key :: xs)) s)
    (enough : need + 38 + 5*size xs ≤ gas)
    (err : KeyError P w env pending loc n need s m)
    (cont : KeyContinuation P w env pending loc r last n need (key :: xs) s m k) :
    Matches (Related P)
      (perform .terminal (env.state w pending) loc env
        (Spec.Expression.primary w (fuel+1) (args (key :: xs))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have valid := input.toTail.toTokens
  obtain ⟨mid,less⟩ := input.afterKey
  have src : skipCost xs + 5*size (spaces xs) = 7 + 5*size xs := by
    have := valid.tail.length
    unfold skipCost;omega
  obtain ⟨g,rfl⟩ := splitGas gas (2+skipCost xs)
  obtain ⟨t,u,fr,atDollar,here,upper,path⟩ := h.prefix valid.tail cur g
  rw [keySpec valid input.aligned,←Nat.add_assoc,path]
  by_cases yes : head (spaces xs) = 36
  · rw [ite_eq_left yes] at atDollar
    obtain ⟨ys,e⟩ := Control.Path.symbol mid.toTail.toTokens yes
    change spaces xs = .char '$' :: ys at e
    rw [e] at mid here less src ⊢
    obtain ⟨tail,used,eq⟩ := mid.punct (by decide)
    have tokens := mid.toTail.toTokens.tail
    have sizeEq : size (.char '$' :: ys) = size ys + 1 := rfl
    have pay : skipCost ys + 5*size (spaces ys) = 7+5*size ys := by
      have := tokens.length
      unfold skipCost;omega
    obtain ⟨v,rfl⟩ := splitGas g (22+skipCost ys)
    obtain ⟨f,b,keep,poll,after,high,same⟩ := atDollar.next (b := 36)
      (dst := textpc%L.keyFunction_16) tokens here (textstep%L.keyFunction_12 t) (v+22)
    have up := upper.trans high
    obtain ⟨answers,request,closed,success⟩ := Temps.poll poll small
      ((up.memory _ _ (by decide) (by decide)).trans slot) v
    rw [eq,keyPoll,←Nat.add_assoc,same,request]
    have resume (r' : Option UInt8) :
        Matches (Related P) (k env (env.state w pending) (.str (keyText r'),spaces (args ys)))
          (answers (Temps.reply r')) := by
      obtain ⟨z,d,preserve,done,value,kept,run⟩ := success r'
      rw [run,←trimmed tokens]
      have regs : Frame s z keyRegs :=
        ((fr.trans keep).weaken (by decide)).trans (preserve.weaken (by decide))
      exact cont r' tail (less.trans used) regs done ((Kept.upper up).trans kept)
        (Control.Reference.keep after preserve) (value.returned small)
        (by rw [value.idx,BitVec.toNat_ofNat];omega) (by omega)
    apply Matches.request
    intro reply
    cases reply with
    | closed => rw [closed];exact .close
    | idle => exact resume none
    | byte x => exact resume (some x)
  · rw [ite_eq_right yes] at atDollar
    have no : ∀ ys, args (spaces xs) ≠ .char '$' :: ys :=
      fun ys eq => yes ((mid.toTail.toTokens.begins 36).mpr ⟨ys,eq⟩)
    rw [keySyntax k no]
    exact err fr atDollar upper (by omega)

end

/-! Plug the proof for all INKEY$ replies into the continuation
for an ordinary operand. No preselection of a device reply is needed. -/

section
open Interactive.Entry.Flow (size)
open Temps (Kept)
open Spec.Session (perform)

variable {st : Stack} {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat} {n : Nat}
  {fuel : Nat} {pending : Spec.Pending} {k : Success}

theorem keyboard (repair : Correction P) (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n (key::xs) textpc%L.keyFunction s m)
    (enough : budget st (key::xs) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st (key::xs) pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.primary w (fuel+1) (args (key::xs))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  let left := 2328135 + st.credit + 500000 * ((args (key::xs)).length-1)
  have shorter := h.input.afterKey.2.shorter
  have cap := h.capacity
  have pay : left + 38 + 5*size xs ≤ gas := by
    unfold budget at enough
    rw [show size (key::xs) = size xs + 1 from rfl] at enough
    unfold left;omega
  apply keyPrimary pending k h.machine (by omega) h.active.here.slot h.input h.cursor pay
  · intro t u g fr after kept le
    have active := (Kept.upper (n := n) kept).active fr h.active after
    exact active.syntaxError repair pending (by unfold left at le;omega)
  · intro ys t u g answer input used fr after kept cur val idx le
    have lt := used.shorter
    have result := h.advance fr after kept input cur (by omega)
    exact cont used result ⟨val,fun _ _ => by have := h.stack.floor;omega⟩ (by unfold left at le;unfold budget;omega)

end

/-! Operand dispatch for the text interpreter. Prefixes and
conversions call the induction hypothesis with a smaller depth.
The remaining entry sites here are variables and named functions. -/

open Spec (Datum)
open Temps (Init)
open Spec.Session (perform)

variable {st : Stack} {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat} {a n : Nat}
  {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

theorem initKeep {rs : List XReg} (h : Init s) (fr : Frame s t rs)
    (same : ∀ r ∈ [XReg.X23,.X15,.X14,.X17], r ∉ rs := by decide) : Init t :=
  ⟨(fr.reg _ (same _ (by decide))).trans h.sign,
   (fr.reg _ (same _ (by decide))).trans h.mantissa,
   (fr.reg _ (same _ (by decide))).trans h.width,
   (fr.reg _ (same _ (by decide))).trans h.exponent⟩

def Named (P : Invariant) : Prop :=
  ∀ {w shadow env r loc lines last dst st n xs s m gas fuel} (pending : Spec.Pending) (k : Success),
    (∀ i ≤ fuel, Parse P i) →
    Top w env shadow r loc lines last dst st n xs (Primary.kind (head xs)).entryPC s m →
    Init s → (Primary.kind (head xs) = .variable ∨ Primary.kind (head xs) = .call) →
    4 * (args xs).length ≤ fuel → budget st xs ≤ gas →
    Next P w shadow r loc lines last dst st xs pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.primary w (fuel+1) (args xs)) k)
      (Console.cycle .terminal gas (.running none m))

theorem first (repair : Correction P) (other : Named P) (sub : ∀ i ≤ fuel, Parse P i)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.unary s m)
    (init : Init s) (depth : 4 * (args xs).length ≤ fuel) (enough : budget st xs + 60 ≤ gas)
    (cont : Next P w shadow r loc lines last dst st xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.primary w (fuel+1) (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 12
  obtain ⟨j,t,u,le,fr,arrive,kept,eq⟩ := Unary.dispatch (b := head xs) h.machine h.cursor.head g
  have a := h.move fr arrive kept
  have ai := initKeep init fr
  rw [eq]
  by_cases missing : delimiter (head xs)
  · have empty : args xs = [] := (Control.Path.empty h.input.toTail.toTokens).mpr missing
    rw [empty,Spec.Expression.primary]
    have pc : Unary.start (head xs) = Control.failure .missing := by
      unfold delimiter at missing
      rw [Unary.start,ite_eq_left missing];rfl
    rw [pc] at a
    exact a.active.fail repair .missing pending (by unfold budget at enough;omega)
  by_cases skip : Unary.start (head xs) = textpc%L.unary_48
  case neg => exact Unary.prefixOp repair (sub fuel (by omega)) pending k a ai missing skip depth (by omega) cont
  rw [skip] at a
  obtain ⟨left,rfl⟩ := splitGas j 9
  obtain ⟨z,fz,tag,path⟩ := Unary.choose (b := head xs) a.cursor.head
  obtain ⟨p,v,low,atZ,hz,step⟩ := a.machine.walk path left
  have d := a.move fz atZ hz
  have di := initKeep ai fz
  rw [step]
  cases convert : Unary.conversion (head xs) with
  | some kind =>
    simp only [convert,Option.isSome_some,ite_true] at d
    exact Convert.correct repair (sub fuel (by omega)) pending k d di convert (tag _ convert) depth (by omega) cont
  | none =>
    simp only [convert,Option.isSome_none,Bool.false_eq_true,ite_false] at d
    obtain ⟨pay,rfl⟩ := splitGas p 21
    obtain ⟨used,e,b,ge,fe,atE,he,same⟩ := Primary.dispatch (b := head xs) d.machine d.cursor.head pay
    have result := d.move fe atE he
    rw [same]
    by_cases keyTest : Primary.kind (head xs) = .key
    · rw [keyTest] at result
      obtain ⟨ys,rfl⟩ := (Primary.key_iff h.input.toTail.toTokens).mp keyTest
      exact keyboard repair pending k result (by omega) cont
    by_cases bad : Primary.kind (head xs) = .invalid
    · rw [bad] at result
      rw [Primary.invalid h.input.toTail.toTokens h.input.aligned fuel convert bad]
      exact result.active.syntaxError repair pending (by unfold budget at enough;omega)
    by_cases quote : Primary.kind (head xs) = .literal
    · rw [quote] at result
      obtain ⟨ys,rfl⟩ := (Primary.quote_iff h.input.toTail.toTokens).mp quote
      exact literal pending k result (by unfold Literal.quote;omega) cont
    have ei := initKeep di fe
    by_cases num : Primary.kind (head xs) = .number
    case neg =>
      have name : Primary.kind (head xs) = .variable ∨ Primary.kind (head xs) = .call := by
        generalize Primary.kind (head xs) = a at keyTest bad quote num ⊢
        cases a <;> first | exact .inl rfl | exact .inr rfl |
          exact False.elim (keyTest rfl) | exact False.elim (bad rfl) |
          exact False.elim (quote rfl) | exact False.elim (num rfl)
      exact other pending k sub result ei name depth (by omega) cont
    rw [num] at result
    obtain ⟨j,rfl⟩ := splitGas used 18
    obtain ⟨g,t,u,le,fr,arrive,kept,eq⟩ := Number.dispatch (b := head xs) result.machine result.cursor.head num j
    have top := result.move fr arrive kept
    have ti := initKeep ei fr
    rw [eq]
    rcases Number.other h.input.toTail.toTokens missing with ⟨v,xs,rfl⟩ | tag
    · rw [Number.numeric] at top
      exact Number.primary pending k top ti (by omega) cont
    by_cases badPC : Number.route (head xs) = textpc%L.variable
    · exact Number.Reject.correct repair pending k top num skip badPC (by omega)
    by_cases dot : head xs = 46
    · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '.' :: ys := Control.Path.symbol h.input.toTail.toTokens dot
      exact Number.point pending k top ti (by omega) cont
    have remain : ∀ b : UInt8, (b = 11 ∨ b = 12 ∨ 32 ≤ b.toNat) →
        Number.route b ≠ textpc%L.variable → b ≠ 46 →
        ((b = 11 ∨ b = 12) ∧ Number.route b = textpc%L.based) ∨
        (Interactive.Entry.Reader.digit b ∧ Number.route b = textpc%L.integerDigit) := by decide +kernel
    rcases remain _ tag badPC dot with ⟨test,locate⟩|⟨test,locate⟩ <;> rw [locate] at top
    · obtain ⟨base,x,ys,rfl,kind⟩ := Radix.prefixTag h.input.toTail.toTokens test
      exact Radix.tagged repair pending k top kind ti (by omega) cont
    · exact Radix.digits repair pending k top test ti (by omega) cont

end GWBasic.Proofs.Text.Expression
