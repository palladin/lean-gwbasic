import GWBasic.Spec.TextStorage
import GWBasic.Proofs.Text.Encoding

/-! Give the specification's imperative textSize loop a one-iteration
rule. The equality to the actual for-loop is checked by reduction. -/

namespace GWBasic.Proofs.Text.Measure

open Spec (Code Token textSize textKeywords identifier)
open Spec.Tokenizer

abbrev Counter := Option Nat × Nat × Code × Bool × Bool

def digit (base : Token) : Token → Bool
  | .char c => radixDigit base c
  | _ => false

def step (_ : Nat) (s : Counter) : Id (ForInStep Counter) :=
  let n := s.2.1
  let xs := s.2.2.1
  let q := s.2.2.2.1
  let data := s.2.2.2.2
  match xs with
  | t :: ts =>
    let k := n + t.size
    if t == .char '"' then .yield (none,k,ts,!q,data)
    else if q then .yield (none,k,ts,q,data)
    else
      let next := fun (d : Bool) =>
        if d then ForInStep.yield (none,k,ts,q,d)
        else
          match t with
          | .keyword .rem | .char '\'' => .done (some (k + ts.length),k,ts,q,d)
          | .keyword .data => .yield (none,k,ts,q,true)
          | .hex | .octal =>
            let len := (ts.takeWhile (digit t)).length
            .yield (none,k+len,ts.drop len,q,d)
          | .char c =>
            if c.isAlpha then
              let (word, more) := identifier (t :: ts)
              if textKeywords.contains word then .yield (none,k,more,q,d)
              else .yield (none,k+word.length-1,more,q,d)
            else .yield (none,k,ts,q,d)
          | _ => .yield (none,k,ts,q,d)
      if t == .char ':' then next false else next data
  | [] => .done (none,n,xs,q,data)

def finish (s : Counter) : Nat :=
  match s.1 with
  | some r => r
  | none => s.2.1

def run (indices : List Nat) (s : Counter) := finish (forIn (m := Id) indices s step)

theorem measure (ts : Code) :
    textSize ts = run (List.range' 0 ts.length) (none,0,ts,false,false) := by
  unfold textSize
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  simp only [run, finish, Id.run, bind, pure, Pure.pure, Bind.bind]
  generalize eq : (forIn (m := Id) (List.range' 0 ts.length) (none,0,ts,false,false) _ : Id Counter) = s
  suffices s = forIn (m := Id) (List.range' 0 ts.length) (none,0,ts,false,false) step by
    rw [← this]
    cases s.1 <;> rfl
  rw [← eq]
  apply congrArg (forIn (m := Id) (List.range' 0 ts.length) (none,0,ts,false,false))
  funext i s
  rcases s with ⟨_, n, _|⟨t,ts⟩, q, d⟩
  · rfl
  cases t with
  | keyword k => cases k <;> rfl
  | char c =>
    by_cases h : c = '\''
    · subst c; rfl
    simp [step]
  | _ => rfl

/-- Count a suffix for any starting counter with enough iterations. -/
def Counts (q d : Bool) (ts : Code) (cost : Nat) : Prop :=
  ∀ (n : Nat) (indices : List Nat), ts.length ≤ indices.length →
    run indices (none,n,ts,q,d) = n + cost

variable {q d q' d' : Bool} {ts us : Code} {cost delta : Nat}

theorem Counts.size (h : Counts false false ts cost) : textSize ts = cost := by
  rw [measure, h _ _ (by simp), Nat.zero_add]

theorem nil (q d : Bool) : Counts q d [] 0 := by
  intro n is _
  cases is with
  | nil => rfl
  | cons i is =>
    rw [run, List.forIn_cons]
    rfl

theorem next (h : Counts q' d' us cost) (lt : us.length < ts.length)
    (action : ∀ i n, step i (none,n,ts,q,d) = .yield (none,n+delta,us,q',d')) :
    Counts q d ts (delta + cost) := by
  intro n is enough
  cases is with
  | nil => simp only [List.length_nil] at enough; omega
  | cons i is =>
    rw [run, List.forIn_cons, action]
    exact (h (n+delta) is (by simp only [List.length_cons] at enough; omega)).trans (Nat.add_assoc ..)

theorem last (pos : 0 < ts.length)
    (action : ∀ i n, ∃ s, step i (none,n,ts,q,d) = .done s ∧ finish s = n + cost) :
    Counts q d ts cost := by
  intro n is enough
  cases is with
  | nil => simp only [List.length_nil] at enough; omega
  | cons i is =>
    obtain ⟨s, act, finish⟩ := action i n
    rw [run, List.forIn_cons, act]
    exact finish

end GWBasic.Proofs.Text.Measure
