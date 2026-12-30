import GWBasic.Proofs.Text.Expression.Radix.Enter

/-! Complete the physical and source paths for all uncompressed numeric
tokens. A failed digit update stops before the next character is read. -/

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

namespace Radix

open Interactive.Entry.Scan.Extended (exec region)
open Interactive.Entry.Flow.Expression.Radix (Base)
open Interactive.Entry.Flow (head_cons)
variable {base : Base} {x : Token} {cs : List Char}

theorem correct {value : Nat} (repair : Correction P)
    (h : Top w env shadow r loc lines last dst st n ys pc s m)
    (input : Input r (spaces xs)) (used : Consumed ys (spaces xs))
    (path : Outcome last (budget st (spaces xs)) base value xs s (exec gas pc s))
    (cont : Next P w shadow r loc lines last dst st ys pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (result base value xs) k) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,t,le,run,fr,success⟩ := path
  have final : region.cut (endpoint base value) = true := by
    unfold endpoint;split <;> decide +kernel
  obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := region) h.machine.rep
    (run.trans (Block.exit final g t))
  have after : At n (endpoint base value) t u := ⟨rep,h.machine.area.upper kept⟩
  rw [same,result]
  unfold endpoint at after
  split
  · rename_i ok
    rw [ite_eq_left ok] at after
    obtain ⟨cur,held⟩ := success ok
    have := used.shorter
    have top := h.advance fr after (.upper kept) input cur (by have := h.capacity;omega)
    have ret : ValueAt st.floor n t u.data (.num (.integer value.toInt16)) := ⟨.num held,fun _ => nofun⟩
    exact cont used top ret le
  · rename_i bad
    rw [ite_eq_right bad] at after
    have active := (Kept.upper (n := n) kept).active fr h.active after
    exact active.fail repair .overflow pending (by unfold budget at le;omega)

theorem tagged (repair : Correction P) (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n (x::ys) textpc%L.based s m)
    (tag : prefixed base x) (init : Init s) (enough : budget st (x::ys) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st (x::ys) pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.primary w (fuel+1) (args (x::ys))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨cs,xs,span,rfl⟩ := based tag h.input.aligned
  have src : Tail r (seq cs xs) := by
    rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact h.input.toTail.drop h.input.shape.step
  have tokens := span.tokens src.toTokens
  obtain ⟨a,b,c⟩ := span.sizes
  have len := tokens.length
  have start : (args (x :: seq cs xs)).length = (args (seq cs xs)).length+1 ∧
      size (x :: seq cs xs) = size (seq cs xs)+1 ∧ rest (x :: seq cs xs) = rest (seq cs xs) := by
    rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩
  have lt : (args (spaces xs)).length ≤ (args xs).length := by
    rw [trimmed tokens];exact (List.dropWhile_suffix _).length_le
  have taken : Taken (x :: seq cs xs) (seq cs xs) := by
    rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact .one rfl
  have used : Consumed (x :: seq cs xs) (spaces xs) :=
    ⟨by omega,by omega,by rw [sameRest tokens,start.2.2,c],(taken.trans span.taken).spaced⟩
  have pay : budget st (spaces xs)+41+36*cs.length+leading (packed xs)*5 ≤ gas := by
    unfold budget at enough ⊢;omega
  rw [span.tagged tag tokens]
  exact correct repair h (span.input src) used (span.taggedRun tag src.toTokens h.cursor init pay) cont

theorem plain (repair : Correction P) (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n (.char c::ys) textpc%L.integerDigit s m)
    (digit : c.isDigit) (init : Init s) (enough : budget st (.char c::ys) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st (.char c::ys) pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.primary w (fuel+1) (args (.char c::ys))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨cs,xs,span,rfl⟩ := decimal digit h.input.aligned
  have src : Tail r (seq (c::cs) xs) := h.input.toTail
  have tokens := span.tokens src.toTokens
  obtain ⟨a,b,_⟩ := span.sizes
  have len := tokens.length
  have lt : (args (spaces xs)).length ≤ (args xs).length := by
    rw [trimmed tokens];exact (List.dropWhile_suffix _).length_le
  have pay : budget st (spaces xs)+45+36*cs.length+leading (packed xs)*5 ≤ gas := by
    change budget st (seq (c::cs) xs) ≤ gas at enough
    rw [List.length_cons] at a b
    unfold budget at enough ⊢;omega
  rw [show .char c :: seq cs xs = seq (c::cs) xs from rfl,span.plain tokens]
  exact correct repair h (span.input src) (span.consumed tokens) (span.plainRun src.toTokens h.cursor init pay) cont

theorem prefixTag (valid : Tokens xs) (tag : head xs = 11 ∨ head xs = 12) :
    ∃ base x ys, xs = x::ys ∧ prefixed base x := by
  cases xs with
  | nil => rcases tag with h|h <;> contradiction
  | cons x xs =>
    rw [head_cons] at tag
    cases x with
    | hex => exact ⟨.hex,_,_,rfl,.inl ⟨rfl,rfl⟩⟩
    | octal => exact ⟨.octal,_,_,rfl,.inr ⟨rfl,rfl⟩⟩
    | char d =>
      have ge : 32 ≤ (Interactive.Entry.Store.tag (.char d)).toNat := by
        change 32 ≤ d.toNat.toUInt8.toNat
        rw [Interactive.Entry.Store.Extended.printable_byte (valid.ok d (by simp))]
        exact (valid.ok d (by simp)).1
      rcases tag with h|h <;> rw [h] at ge <;> contradiction
    | keyword key => cases key <;> rcases tag with h|h <;> contradiction
    | numeric v =>
      cases v <;> simp [Interactive.Entry.Store.tag,tokenBytes,Spec.Value.kind] at tag

theorem digits (repair : Correction P) (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.integerDigit s m)
    (digit : Interactive.Entry.Reader.digit (head xs)) (init : Init s) (enough : budget st xs ≤ gas)
    (cont : Next P w shadow r loc lines last dst st xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.primary w (fuel+1) (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have valid := h.input.toTail.toTokens
  obtain ⟨c,ys,rfl,_⟩ := valid.number digit
  have d := Interactive.Entry.Reader.is_digit (head (.char c::ys))
  have eq : Char.ofNat (head (.char c::ys)).toNat = c := Statement.char_code valid.ok
  rw [decide_eq_true digit,eq] at d
  exact plain repair pending k h d init enough cont

end Radix


end GWBasic.Proofs.Text.Expression
