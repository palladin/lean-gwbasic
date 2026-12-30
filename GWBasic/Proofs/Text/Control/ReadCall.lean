import GWBasic.Proofs.Text.Control.Reference
import GWBasic.Proofs.Text.Control.Live
import GWBasic.Proofs.Text.Statement.New

/-! Call the common line reference subroutine, using the actual link
written by BL as the return address. -/

namespace GWBasic.Proofs.Text.Control.Reference

open Core AArch64 Interactive
open Interactive.Entry (Frame Context located get_put splitGas)
open Interactive.Entry.Flow (packed head size splitArgs)
open Interactive.Entry.Reader (digit)
open Statement (Cursor)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (XReg MachineState)

abbrev callRegs : List XReg := .X30 :: readRegs

variable {s t : CPU.State} {stop gas need n : Nat} {xs : Code}
  {w shadow : Spec.Workspace} {env : Spec.Environment} {m : MachineState} {entry pc : Int64}

theorem call (live : Live w env shadow entry s m) (a : Tokens xs) (cur : Cursor stop (packed xs) s)
    (d : digit (head xs))
    (bl : Block.atInstruction entry s = .ok (.internal,located textpc%L.readLineNumber
      (s.put .X30 pc.toUInt64.toBitVec)))
    (budget : need+5+13*size xs ≤ gas)
    (ordinary : entry ≠ ImageIndex.pollPC := by decide +kernel)
    (cut : region.cut pc = true := by decide +kernel) :
    ∃ g t u ys v, need ≤ g ∧ Frame s t callRegs ∧ Cursor stop (packed ys) t ∧ v ≤ 65529 ∧
      t.get .X17 = .ofNat 64 v ∧ (∃ tail, Spec.lineNumber (splitArgs (unpack xs)).1 = some (v,tail) ∧
      spaces tail = (splitArgs (unpack ys)).1) ∧ Skipped xs ys ∧ Live w env shadow pc t u ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨k,rfl⟩ := splitGas gas 1
  obtain ⟨b,step,rep,upper⟩ := Block.single live.here.rep ordinary bl
  let v := s.put .X30 pc.toUInt64.toBitVec
  have fr : Frame s v [.X30] := Frame.refl.put (by decide)
  have link : CPU.returnPC v .X30 = pc := by unfold CPU.returnPC v; rw [get_put,ite_eq_left rfl]
  obtain ⟨g,t,u,ys,num,lo,frame,last,small,val,result,after,actual,memory,path⟩ :=
    run a (keep cur fr) d rep link cut (need := need) (gas := k) (by omega)
  exact ⟨g,t,u,ys,num,lo,(fr.weaken (by simp [callRegs])).trans (frame.weaken (List.subset_cons_of_subset _
    (List.Subset.refl _))),last,small,val,result,after,
    (live.move fr rep upper).move frame actual memory,(Statement.internal_cycle step _).trans path⟩

end GWBasic.Proofs.Text.Control.Reference
