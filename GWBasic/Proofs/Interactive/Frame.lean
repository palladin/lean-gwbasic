import GWBasic.Proofs.Interactive.Memory

/-! Framing and sequential execution for arithmetic code. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

structure Frame (s t : CPU.State) (writes : List XReg) : Prop where
  mem : t.mem = s.mem
  reg : ∀ r : XReg, r ∉ writes → t.get r = s.get r

namespace Frame

variable {s t u : CPU.State} {rs : List XReg}

theorem refl : Frame s s rs := ⟨rfl, fun _ _ => rfl⟩

theorem put (h : Frame s t rs) {r v} (changed : r ∈ rs) :
    Frame s (t.put r v) rs := by
  refine ⟨h.mem, ?_⟩
  intro q keep
  have ne : r ≠ q := by rintro rfl; contradiction
  rw [get_put, ite_eq_right ne, h.reg _ keep]

theorem cmp (h : Frame s t rs) {r v} : Frame s (compared t r v) rs :=
  ⟨h.mem, fun r keep => h.reg r keep⟩

theorem trans (h : Frame s t rs) (after : Frame t u rs) : Frame s u rs :=
  ⟨after.mem.trans h.mem, fun r keep => (after.reg r keep).trans (h.reg r keep)⟩

theorem weaken {more : List XReg} (h : Frame s t rs) (sub : rs ⊆ more) : Frame s t more :=
  ⟨h.mem, fun r keep => h.reg r (fun touched => keep (sub touched))⟩

end Frame

macro "keep_registers" : tactic => `(tactic| (
  repeat' first
    | refine Frame.put ?_ (by decide)
    | refine Frame.cmp ?_
    | exact Frame.refl))

theorem compared_eq (s : CPU.State) (r : XReg) (value : Word) :
    (compared s r value).equal = (s.get r == value) := rfl
theorem compared_ge (s : CPU.State) (r : XReg) (value : Word) :
    (compared s r value).ge = decide (value ≤ s.get r) := rfl

open Lean Parser.Tactic in
macro "execute_pc " lo:num " .. " hi:num : tactic => do
  let mut rules := #[]
  for addr in [lo.getNat : hi.getNat + 1 : 4] do
    let lemma := mkIdent s!"at{addr}".toName
    rules := rules.push (← `(rwRule| more ($lemma _)))
  `(tactic| rw [$rules,*])

macro "execute_pc " lo:ident " .. " hi:ident : tactic => do
  `(tactic| execute_pc $(← Site.number lo):num .. $(← Site.number hi):num)

end GWBasic.Proofs.Interactive.Entry
