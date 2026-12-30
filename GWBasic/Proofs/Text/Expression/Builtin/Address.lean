import GWBasic.Proofs.Text.Expression.Builtin.String

/-! A stringPointer call inside an expression preserves the operator stack, saved slots and temporary area. -/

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

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)
variable {c : Context st dst f} {target : Int64}
variable {done : Action.Done Datum} {x : String} {i : Word}


theorem addressOf (h : Top w env shadow r loc lines last target st n xs pc s m)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.stringPointer
      (s.put .X30 next.toUInt64.toBitVec))) (tag : s.get .X15 = 1)
    (slot : StringAt m.data (s.get .X17) x) (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t b, Top w env shadow r loc lines last target st n xs next t b ∧
      t.get .X17 = address (s.get .X17) ∧ StringAt b.data (s.get .X17) x ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨q,a,fq,lr,run,kq,first⟩ := Pointer.call h.active bl (gas+3) plain
  rw [tag,ite_eq_left (by decide)] at run
  obtain ⟨t,b,ft,last',ptr,kt,second⟩ := Pointer.compute run lr gas
  rw [fq.reg _ (by decide)] at ptr
  have fr : Frame s t Pointer.changes := (fq.weaken (by decide)).trans (ft.weaken (by decide))
  have k := kq.trans kt
  have after : At n next t b := ⟨last'.here.rep,h.machine.area.upper k⟩
  exact ⟨t,b,h.move fr after k,ptr,slot.keep k,first.trans second⟩

end Builtin

end GWBasic.Proofs.Text.Expression
