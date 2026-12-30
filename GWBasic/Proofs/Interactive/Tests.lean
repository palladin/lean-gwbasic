import GWBasic.Proofs.Interactive.Frame

/-! A sequence of CMP and conditional branch pairs. The address
selected depends only on the register at entry. Earlier matches can
leave extra gas, but every branch preserves all registers and memory. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

namespace Test

inductive Op where
  | eq | ne | lt | ge

structure Case where
  op : Op
  rhs : Word
  yes : Int64

def Case.holds (c : Case) (x : Word) : Bool :=
  match c.op with
  | .eq => x == c.rhs
  | .ne => !(x == c.rhs)
  | .lt => !decide (c.rhs ≤ x)
  | .ge => decide (c.rhs ≤ x)

def select (fallback : Int64) (x : Word) : List Case → Int64
  | [] => fallback
  | c :: tail => if c.holds x then c.yes else select fallback x tail

inductive Checks {α : Type _} (go : Nat → Int64 → CPU.State → α) (r : XReg)
    (exitPC : Int64) : Int64 → List Case → Prop where
  | nil : Checks go r exitPC exitPC []
  | cons {c cs pc next}
      (pair : ∀ gas s, go (gas + 2) pc s =
        go gas (if c.holds (s.get r) then c.yes else next) (compared s r c.rhs))
      (rest : Checks go r exitPC next cs) : Checks go r exitPC pc (c :: cs)

theorem Checks.runSegment {α : Type _} {go : Nat → Int64 → CPU.State → α} {r pc exitPC cs}
    (chain : Checks go r exitPC pc cs) (s : CPU.State) (gas : Nat) :
    ∃ (g : Nat) (t : CPU.State), gas ≤ g ∧ Frame s t [] ∧
      go (gas + cs.length * 2) pc s = go g (select exitPC (s.get r) cs) t := by
  induction chain generalizing s with
  | nil => exact ⟨_, s, Nat.le_refl _, Frame.refl, rfl⟩
  | @cons c cs pc next pair _ ih =>
    rw [List.length_cons, Nat.succ_mul, ← Nat.add_assoc, pair, select]
    split
    · exact ⟨_, compared s r c.rhs, Nat.le_add_right _ _, Frame.refl.cmp, rfl⟩
    · obtain ⟨g, t, enough, fr, run⟩ := ih (compared s r c.rhs)
      exact ⟨g, t, enough, Frame.refl.cmp.trans fr, run⟩

abbrev Chain := Checks segment

theorem Chain.run {r pc exitPC cs} (chain : Chain r exitPC pc cs) (s : CPU.State) (gas : Nat) :
    ∃ (g : Nat) (t : CPU.State), gas ≤ g ∧ Frame s t [] ∧
      exec (gas + cs.length * 2) pc s = exec g (select exitPC (s.get r) cs) t := by
  obtain ⟨g, t, enough, fr, run⟩ := chain.runSegment s gas
  exact ⟨g, t, enough, fr, segment_exec run⟩

end Test

/-- Prove one link, giving the CMP and branch lemma names and the
fallthrough PC. The two instructions determine the condition. -/
macro "test_pair " x:term:max y:term:max next:term:max : tactic => `(tactic| (
  refine Test.Checks.cons (next := $next) ?_ ?_
  · intro gas s
    rw [internal ($x _), internal ($y _)]
    rfl))

open Lean Parser.Tactic in
/-- Check consecutive CMP/branch pairs up to the fallthrough address.
Every pair uses its two instruction proofs from the linked quotation. -/
macro "test_chain " lo:num " to " hi:num : tactic => do
  unless lo.getNat ≤ hi.getNat && (hi.getNat - lo.getNat) % 8 == 0 do
    Lean.Macro.throwError "expected a range of whole CMP/branch pairs"
  let mut pairs := #[]
  for addr in [lo.getNat : hi.getNat : 8] do
    let a := mkIdent s!"at{addr}".toName
    let b := mkIdent s!"at{addr+4}".toName
    let next := Syntax.mkNumLit (toString (addr+8))
    pairs := pairs.push (← `(tactic| test_pair $a $b $next))
  `(tactic| ($pairs:tactic*; exact .nil))

macro "test_chain " lo:ident " to " hi:ident : tactic => do
  `(tactic| test_chain $(← Site.number lo):num to $(← Site.number hi):num)

end GWBasic.Proofs.Interactive.Entry
