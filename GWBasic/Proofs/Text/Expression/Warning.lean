import GWBasic.Proofs.Text.Expression.Top

/-! A diagnostic inside an expression can start a fresh output line. -/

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

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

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


variable {rs : List XReg} {st : Stack} {next : Int64}

theorem Top.update (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (fr : Frame s t rs) (after : At n next t u) (kept : CPU.PreservesUpper m.data u.data)
    (col : Nat) (bound : col ≤ 80) (pos : t.get .X13 = .ofNat 64 col)
    (save : ∀ r ∈ [XReg.X1,.X2,.X4,.X6,.X9,.X10,.X11,.X12,.X24,.X28],r ∉ rs := by decide) :
    Top w (env.move col bound) shadow r loc lines last dst st n xs next t u := by
  have live := h.active.move fr after.rep kept (save _ (by decide)) (save _ (by decide))
  exact ⟨h.ok,h.input,h.source.keep fr (save _ (by decide)) (save _ (by decide)) (save _ (by decide)),
    ⟨live,h.active.origin.keep (fr.reg _ (save _ (by decide))) (fr.reg _ (save _ (by decide)))
      (fr.reg _ (save _ (by decide))),pos,h.active.frames.same fr.mem⟩,
    keep h.cursor fr (save _ (by decide)) (save _ (by decide)),after.area.count,h.capacity,
    h.stack.keep fr (.upper kept) (Nat.le_refl _) (save _ (by decide)),h.room,
    by unfold CPU.returnPC;rw [fr.reg _ (save _ (by decide))];exact h.link,h.depth,
    h.saved.frame fr (.upper kept) (.inl (save _ (by decide)))⟩


end GWBasic.Proofs.Text.Expression
