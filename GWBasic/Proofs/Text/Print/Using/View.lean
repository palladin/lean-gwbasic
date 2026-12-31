import GWBasic.Proofs.Text.Print.Using.Total

/-! PRINT USING keeps the statement cursor live with a 64-byte format
frame below the caller. Only the stack pointer changes. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame located Scratch)
open Expression (Input Consumed)
open Expression.Temps (At skipCost)
open Expression.Builtin.Str (fixed)
open Expression.Calls (Space)
open Kraken.AArch64 (MachineState XReg)
open Statement (Fragment)
open Spec (Code)

abbrev View := Evaluation.FocusAt sp

namespace View

variable {m u : MachineState} {s t : CPU.State} {n : Nat} {pc dst : Int64}
  {rs : List XReg} {c : Char} {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {stop : Nat} {xs : Code} {r : Fragment}

theorem stack (h : View w env shadow r loc lines stop n xs pc s m) : Space m.data sp := by
  refine ⟨by rw [h.active.here.stack];rfl,by decide,by decide,by decide,?_⟩
  intro i lo hi
  exact h.active.saved.persistent.mapped i (by unfold StableRange;omega)

theorem machine (h : View w env shadow r loc lines last n xs pc s m) : At n pc s m :=
  Evaluation.FocusAt.machine h

theorem move (h : View w env shadow r loc lines last n xs pc s m)
    (fr : Frame s t rs) (after : At n dst t u) (kept : CPU.PreservesUpper m.data u.data)
    (save : ∀ r ∈ Evaluation.FocusAt.columnRegs, r ∉ rs := by decide) :
    View w env shadow r loc lines last n xs dst t u :=
  Evaluation.FocusAt.move h fr after kept save

theorem update
    (h : View w env shadow r loc lines last n xs pc s m)
    (fr : Frame s t rs) (after : At n dst t u) (kept : CPU.PreservesUpper m.data u.data)
    (col : Nat) (bound : col ≤ 80) (pos : t.get .X13 = .ofNat 64 col)
    (save : ∀ r ∈ Evaluation.FocusAt.cursorRegs, r ∉ rs := by decide) :
    View w (env.move col bound) shadow r loc lines last n xs dst t u :=
  Evaluation.FocusAt.update h fr after kept col bound pos save

theorem advance (h : View w env shadow r loc lines last n (.char c::xs) pc s m)
    (input : Input r (Spec.spaces xs)) (used : Consumed (.char c::xs) (Spec.spaces xs))
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar (s.put .X30 dst.toUInt64.toBitVec)))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, CPU.PreservesUpper m.data u.data ∧ View w env shadow r loc lines last n (Spec.spaces xs) dst t u ∧
      Console.cycle .terminal (gas+skipCost xs) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨t, u, _, kept, next, eq⟩ := h.next input used bl gas plain
  exact ⟨t, u, kept, next, eq⟩

theorem limit (h : View w env shadow r loc lines stop n xs pc s m) : stop < 64000 :=
  Print.limit h

theorem preserved (h : View w env shadow r loc lines stop n xs pc s m)
    (fr : Scratch 64000 s t fixed)
    (last : At n dst t u) (kept : CPU.PreservesUpper m.data u.data) :
    View w env shadow r loc lines stop n xs dst t u :=
  Print.preserved h fr last kept

end View

end GWBasic.Proofs.Text.Print.Using
