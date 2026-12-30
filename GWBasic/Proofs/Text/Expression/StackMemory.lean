import GWBasic.Proofs.Text.Expression.Top
import GWBasic.Proofs.Interactive.Display.Scratch

/-! The operator area begins above the program table, the variables
and the entire command buffer, including the terminating zero. -/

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


open Interactive.Entry (Scratch get_write byte_widen)
open Control.Path (exec more nextRegs)
variable {st : Stack} {b : UInt8} {next : Int64}

namespace Stack

abbrev savedRegs : List XReg := [.X9,.X10,.X11,.X12,.X13,.X24,.X28]
abbrev Preserved (s t : CPU.State) := Scratch 64000 s t savedRegs

theorem boundary (h : Top w env shadow r loc lines last dst st n xs pc s m) :
    last < 64000 := by
  cases h.source with
  | direct =>
    unfold Fragment.stop
    have := Statement.code_bound r.origin
    omega
  | stored pos =>
    have fits := (h.active.recordAt pos).fits
    rw [Interactive.Entry.Store.Extended.record_length] at fits
    unfold Control.stop
    omega

abbrev statementRegs : List XReg := [.X9,.X10,.X11,.X12,.X13,.X24]

theorem callerSource (src : SourceAt w shadow r s loc lines last) (fr : Scratch 64000 s t statementRegs) :
    SourceAt w shadow r t loc lines last := by
  cases src with
  | direct buf =>
    refine .direct (fr.low buf ?_)
    have := Statement.code_bound r.origin
    rw [List.length_append,List.length_singleton]
    omega
  | stored p b m k =>
    exact .stored p ((fr.reg _ (by decide)).trans b) ((fr.reg _ (by decide)).trans m)
      ((fr.reg _ (by decide)).trans k)

theorem callerActive {sp} (before : Active w env shadow loc lines pc s m sp) (fr : Scratch 64000 s t statementRegs)
    (after : At a next t u) (h : Kept n m.data u.data) :
    Active w env shadow loc lines next t u sp := by
  have mem := before.saved
  have vars : Variables env t u.data := mem.variables.keep (by
    intro i lo hi
    have one : bytesAt s i [s.read (.ofNat 64 i)] := bytesAt.cons.mpr ⟨rfl,bytesAt.nil⟩
    exact (bytesAt.cons.mp (fr.low one (by simp;omega))).1)
    (h.memory 65952 8 (by decide) (by decide) (by decide) (.inl
      (by change 65952 + 8 ≤ Temps.start n;unfold Temps.start;omega)))
    (h.memory 65976 8 (by decide) (by decide) (by decide) (.inl
      (by change 65976 + 8 ≤ Temps.start n;unfold Temps.start;omega)))
  have live : Control.Live w env shadow next t u sp :=
    ⟨⟨mem.table,mem.cells,mem.fits,h.persistent after.area mem.persistent,vars⟩,
      fr.stored (by decide) before.stored,(fr.reg _ (by decide)).trans before.limit,
      ⟨after.rep,after.area.base,h.stack.trans before.here.stack,
        (h.memory 65936 8 (by decide) (by decide) (by decide)
          (.inl (by change 65936 + 8 ≤ Temps.start n;unfold Temps.start;omega))).trans before.here.slot,
        ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩⟩
  exact ⟨live,before.origin.keep (fr.reg _ (by decide)) (fr.reg _ (by decide)) (fr.reg _ (by decide)),
    (fr.reg _ (by decide)).trans before.column,before.frames.preserve (fun buf region => fr.low buf (by omega))⟩

theorem source (src : SourceAt w shadow r s loc lines last) (fr : Preserved s t) :
    SourceAt w shadow r t loc lines last :=
  callerSource src (fr.weaken (Nat.le_refl _) (by decide))

theorem active {sp} (before : Active w env shadow loc lines pc s m sp) (fr : Preserved s t)
    (after : At a next t u) (h : Kept n m.data u.data) :
    Active w env shadow loc lines next t u sp :=
  callerActive before (fr.weaken (Nat.le_refl _) (by decide)) after h

end Stack

end GWBasic.Proofs.Text.Expression
