import Reference.AArch64.Dispatch
import Reference.Interpreter.Interpret
import GWBasic.Proofs.Core.Program
import GWBasic.Proofs.Core.Observation

namespace GWBasic.Reference.AArch64

open Kraken.AArch64 (MachineState)

/-- Equal budgets give identical trees, including exhaustion. Independent
budgets give complete, identical prefixes up to the smaller budget. -/
private structure Correspond (f g : Nat) (x y : ExecutionTree) : Prop where
  same : f = g → x = y
  prefixes : ∀ n, n ≤ f → n ≤ g →
    Complete (takeEvents n x) ∧ takeEvents n x = takeEvents n y

private theorem Correspond.send {f g : Nat} {x y : ExecutionTree} (h : Correspond f g x y)
    (op : BasicEffect Unit) (cost : Nat) (bound : cost ≤ 1) :
    Correspond (f + cost) (g + cost) (.impure op (fun _ => x)) (.impure op (fun _ => y)) := by
  constructor
  · intro eq
    rw [h.same (by omega)]
  · intro n hf hg
    cases n with
    | zero => exact ⟨True.intro, rfl⟩
    | succ n =>
      obtain ⟨complete, eq⟩ := h.prefixes n (by omega) (by omega)
      exact ⟨fun _ => complete, sameRequest op _ _ n (fun _ => eq)⟩

/-- A matched statement can only recurse at another represented state.
Additional print requests consume no statement fuel. -/
private theorem Matches.run {f g : Nat} {self : BasicState → Program BasicEffect Outcome}
    {k : MachineState → Execution} {x y} (h : Matches k x y)
    (ih : ∀ state s, Represents state s →
      Correspond f g ((Except.ok <$> self state).run f) ((k s).run g)) :
    Correspond f g ((Except.ok <$> (x >>= Control.resume self)).run f) (y.run g) := by
  induction h with
  | done outcome =>
    constructor
    · intro; rfl
    · intro n _ _
      cases n <;> exact ⟨True.intro, rfl⟩
  | next rep => exact ih _ _ rep
  | send op _ rest => exact rest.send op 0 (by decide)

private theorem correspond {state : BasicState} {s : MachineState}
    (h : Represents state s) (f g : Nat) :
    Correspond f g ((Except.ok <$> interpret state).run f) ((interpretKraken s).run g) := by
  induction f generalizing state s g with
  | zero =>
    constructor
    · rintro rfl; rfl
    · intro n hn _
      cases Nat.eq_zero_of_le_zero hn
      exact ⟨True.intro, rfl⟩
  | succ f ih =>
    cases g with
    | zero =>
      constructor
      · intro eq; contradiction
      · intro n _ hn
        cases Nat.eq_zero_of_le_zero hn
        exact ⟨True.intro, rfl⟩
    | succ g =>
      obtain ⟨self, unroll, recur⟩ := Program.run_fix_succ interpret.body f
      obtain ⟨k, machine, loop⟩ := Program.run_fix_succ interpretKraken.body g
      obtain ⟨rest, step, matched⟩ := dispatch_spec k h
      unfold interpret interpretKraken
      rw [Program.run_map, unroll, ← Program.run_map, machine, interpret.body, step]
      refine (matched.run (self := self) (f := f) (g := g) ?_).send .step 1 (by decide)
      intro next t rep
      rw [Program.run_map, recur, ← Program.run_map, loop]
      exact ih rep g

/-- The two interpreters agree from any represented dispatch state. -/
theorem interpreter_correct {state : BasicState} {s : MachineState}
    (h : Represents state s) :
    Agree (Except.ok <$> interpret state : Execution).run (interpretKraken s).run := by
  apply agree_iff_prefixes.mpr
  intro n
  exact ⟨n, n, fun f g hfg => (correspond h f g).prefixes n hfg.1 hfg.2⟩

private theorem loaded_correspond {p : Listing} {s : MachineState} (h : load p = .ok s)
    (f g : Nat) :
    Correspond f g ((Except.ok <$> interpretListing p).run f) (runKraken s g) := by
  have entry := runKraken_entry h
  unfold interpretListing
  cases initial : BasicState.initial? p with
  | none =>
    rw [initial] at entry
    rw [entry g]
    constructor
    · intro; rfl
    · intro n _ _
      cases n <;> exact ⟨True.intro, rfl⟩
  | some state =>
    rw [initial] at entry
    obtain ⟨t, rep, start⟩ := entry
    rw [start]
    exact correspond rep f g

/-- At the same statement limit, even the location of fuel exhaustion matches. -/
theorem runKraken_eq {p : Listing} {s : MachineState} (h : load p = .ok s) (fuel : Nat) :
    runKraken s fuel = (Except.ok <$> interpretListing p : Execution).run fuel :=
  ((loaded_correspond h fuel fuel).same rfl).symm

/-- A budget of n statements on each side suffices for n observations.
The budgets may be increased independently. -/
theorem listing_prefixes {p : Listing} {s : MachineState} (h : load p = .ok s)
    (n f g : Nat) (hf : n ≤ f) (hg : n ≤ g) :
    Complete (takeEvents n ((Except.ok <$> interpretListing p : Execution).run f)) ∧
    takeEvents n ((Except.ok <$> interpretListing p : Execution).run f) =
      takeEvents n (runKraken s g) :=
  (loaded_correspond h f g).prefixes n hf hg

/-- Every successfully loaded listing agrees with Lean, including empty listings,
infinite loops, fall-through and missing jump targets. -/
theorem listing_correct {p : Listing} {s : MachineState} (h : load p = .ok s) :
    Agree (Except.ok <$> interpretListing p : Execution).run (runKraken s) := by
  apply agree_iff_prefixes.mpr
  intro n
  exact ⟨n, n, fun f g hfg => listing_prefixes h n f g hfg.1 hfg.2⟩

end GWBasic.Reference.AArch64
