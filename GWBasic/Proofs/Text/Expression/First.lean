import GWBasic.Proofs.Text.Expression.Keyboard
import GWBasic.Proofs.Text.Expression.Select
import GWBasic.Proofs.Text.Expression.Invalid
import GWBasic.Proofs.Text.Expression.Literal
import GWBasic.Proofs.Text.Expression.Radix.Correct
import GWBasic.Proofs.Text.Expression.BadOperand
import GWBasic.Proofs.Text.Expression.Prefix
import GWBasic.Proofs.Text.Expression.Conversion

/-! Operand dispatch for the text interpreter. Prefixes and
conversions call the induction hypothesis with a smaller depth.
The remaining entry sites here are variables and named functions. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {st : Stack} {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}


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
