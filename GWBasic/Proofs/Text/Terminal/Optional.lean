import GWBasic.Proofs.Text.Terminal.Path

/-! The sentinel 256 is distinct from every converted byte. The comparisons below give the exact branch destinations. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)
open Control.Path (exec more reach)
open Interactive.Entry.Test (Case Checks)
open Evaluation (Focus)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Rest delimiter)
open Interactive.Entry (encoded encoded_append output_match)
variable {rs : List XReg} {newEnv : Runtime}


variable {value : Option Nat} {yes no next : Int64}

theorem absent (small : Small value) (eq : s.get reg = .ofNat 64 (code value)) :
    (compared s reg 256).equal = true ↔ value = none := by
  rw [compared_eq,eq]
  erw [word_eq (j:=256) small.le (by decide)]
  cases value with
  | none => exact iff_of_true rfl rfl
  | some i =>
    have := small i rfl
    simp [code];omega

theorem higher (small : i ≤ 256) (bound : j ≤ 256) (eq : s.get reg = .ofNat 64 i) :
    ((compared s reg (.ofNat 64 j)).ge && !(compared s reg (.ofNat 64 j)).equal) = true ↔ j < i := by
  rw [compared_ge,compared_eq,eq]
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,Ne,
    word_eq small bound,word_le bound small]
  omega

theorem zero (small : i ≤ 256) (eq : s.get reg = .ofNat 64 i) :
    (s.get reg == 0) = true ↔ i = 0 := by
  rw [eq]
  exact word_eq small (by decide : 0 ≤ 256)

theorem Ending.optional (h : Ending w env shadow r loc lines last xs pc s m)
    (small : Small value) (eq : s.get reg = .ofNat 64 (code value))
    (cmp : Block.atInstruction pc s = .ok (.internal,located next (compared s reg 256)))
    (branch : ∀ t, Block.atInstruction next t =
      .ok (.internal,located (if t.equal then yes else no) t)) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (plain' : next ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ b, Ending w env shadow r loc lines last xs (if value = none then yes else no)
      (compared s reg 256) b ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨a,ha,sa⟩ := h.step (rs:=[]) Frame.refl.cmp cmp (gas+1) plain
  obtain ⟨b,hb,sb⟩ := ha.step (rs:=[]) .refl (branch _) gas plain'
  simp only [absent small eq] at hb
  exact ⟨b,hb,sa.trans sb⟩

theorem Ending.jump (h : Ending w env shadow r loc lines last xs pc s m)
    (action : Block.atInstruction pc s = .ok (.internal,located textpc%L.afterStatement s))
    (enough : 1400001 ≤ gas) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    Matches (Related P) (success w env pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 1
  obtain ⟨b,ok,eq⟩ := h.step (rs:=[]) .refl action g plain
  rw [eq]
  exact ok.resume (by omega)

end GWBasic.Proofs.Text.Terminal
