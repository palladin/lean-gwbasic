import GWBasic.Proofs.Interactive.Image

/-! Indexed access to the interpreter. The final short page is allowed
only at the end so division and remainder select the correct opcode. -/

namespace GWBasic.Proofs.Interactive.Image

open Kraken.AArch64 (Instr)

private theorem lookup {p : List (List Instr)} (ok : goodPages p) (i : Nat) :
    p.flatten[i]? = p[i / 64]?.bind (fun page => page[i % 64]?) := by
  induction p generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [goodPages, decide_eq_true_eq] at ok
      rw [List.flatten_cons, List.flatten_nil, List.append_nil]
      by_cases h : i < 64
      · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
      · rw [List.getElem?_eq_none (show x.length ≤ i by omega),
          List.getElem?_eq_none (by simp; omega)]
        rfl
    | cons y ys =>
      simp only [goodPages, Bool.and_eq_true, beq_iff_eq] at ok
      rw [List.flatten_cons, List.getElem?_append, ok.1]
      split
      · rename_i h; rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
      · rw [show i / 64 = (i - 64) / 64 + 1 by omega, List.getElem?_cons_succ,
          ih ok.2, show (i - 64) % 64 = i % 64 by omega]

set_option maxHeartbeats 1500000 in
theorem flatten_lookup (i : Nat) : pages.flatten[i]? = atIndex i :=
  lookup (by decide +kernel) i

end GWBasic.Proofs.Interactive.Image

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.AArch64

def opcode (pc : Int64) : Kraken.AArch64.Instr :=
  (Image.atIndex (index pc)).getD ⟨.W64, .RET (Machine.reg .X30)⟩

def portAt (pc : Int64) : Option Port := Image.ports[pc]?

end GWBasic.Proofs.Interactive.Entry
