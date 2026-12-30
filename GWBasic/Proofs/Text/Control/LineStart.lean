import GWBasic.Proofs.Text.Control.Report
import GWBasic.Proofs.Text.Prefix

/-! Enter a new line if the previous output left the cursor away from the margin. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas)
open Interactive.Entry.Display (newlineRegs margin)
open Interactive.Entry.Extended.Diagnostic
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Spec.Environment} {pc dst : Int64}
  {s t : CPU.State} {m u : MachineState} {col gas : Nat}

private theorem newlinePath (bound : col ≤ 80) (column : s.get .X13 = .ofNat 64 col) :
    ∃ cost t, cost ≤ 11 ∧ exec cost textpc%L.startLine s =
      output (margin col) (exec 0 (CPU.returnPC s .X30) t) ∧ Frame s t newlineRegs ∧ t.get .X13 = 0 := by
  let v := compared s .X13 0
  have zero : v.equal = true ↔ col = 0 := by
    rw [show v = compared s .X13 0 from rfl,compared_eq,beq_iff_eq,column]
    exact Interactive.Entry.Store.ofNat_eq (by omega) (by decide : 0 < 2^64)
  by_cases z : col = 0
  · subst col
    refine ⟨3,v,by decide,?_,Frame.refl.cmp,column⟩
    rw [more (textstep%L.startLine s),more (textstep%L.startLine_4 v),zero.mpr rfl,
      ite_eq_right (by decide),more (textstep%L.startLine_8 v)]
    rfl
  · obtain ⟨t,out,fr,reset⟩ := Interactive.Entry.Display.Extended.newline v 0
    refine ⟨11,t,by decide,?_,Frame.refl.cmp.trans fr,reset⟩
    rw [more (textstep%L.startLine s),more (textstep%L.startLine_4 v),
      ite_eq_left (by simp [← Bool.not_eq_true,zero,z]),margin,ite_eq_right z]
    exact out

theorem Live.startLine {sp} (h : Live w env shadow pc s m sp)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.startLine
      (s.put .X30 dst.toUInt64.toBitVec))) (bound : col ≤ 80) (column : s.get .X13 = .ofNat 64 col)
    (gas : Nat) (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ k t u, gas ≤ k ∧ Frame s t newlineRegs ∧ Live w env shadow dst t u sp ∧ t.get .X13 = 0 ∧
      Console.cycle .terminal (gas+12) (.running none m) =
        output (margin col) (Console.cycle .terminal k (.running none u)) := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  have fr : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨b,step,rep,high⟩ := Block.single h.here.rep ordinary bl
  obtain ⟨cost,t,le,path,tail,reset⟩ := newlinePath bound ((fr.reg _ (by decide)).trans column)
  rw [show CPU.returnPC a .X30 = dst by unfold a CPU.returnPC;rw [get_put,ite_eq_left rfl]] at path
  obtain ⟨k,eq⟩ := splitGas (gas+11) cost
  obtain ⟨u,last,kept,_,same⟩ := Block.append (region:=region) (g:=cost)
    (dst:=located dst t) (bs:=margin col) rep path k
  exact ⟨k,t,u,by omega,(fr.weaken (by decide)).trans tail,h.move ((fr.weaken (by decide)).trans tail) last (high.trans kept),reset,
    (Statement.internal_cycle step (gas+11)).trans (by rw [eq];exact same)⟩

end GWBasic.Proofs.Text.Control
