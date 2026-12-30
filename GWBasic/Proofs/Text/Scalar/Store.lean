import GWBasic.Proofs.Text.Scalar.Update

/-! Specialize the packed write routine to a scalar slot selected in X2. The return address belongs to the calling INPUT or loop handler. -/

namespace GWBasic.Proofs.Text.Scalar

open Core AArch64 Interactive
open Control (Active Live SourceAt)
open Entry (Frame get_put located splitGas)
open Entry.Packed (Holds)
open Entry.Flow.Assignment (name Write)
open Assignment (bank)
open Kraken.AArch64 (MachineState XReg)
open Spec (NumericType Value)
variable {s t : CPU.State} {i : Fin 26} {kind : NumericType} {pc dst : Int64}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {input v : Value} {r : Statement.Fragment} {last gas : Nat}

open Entry.Scan.Extended (region)
open Entry.Flow.Assignment (regs slotBound)
open Entry.Packed renaming bytes → byteCount

theorem store {call : Int64} (h : Active w env shadow loc lines pc s m)
    (val : Holds s v) (conv : outcome (input.coerceTo kind) = some v)
    (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (move : Block.atInstruction pc s = .ok (.internal,located call (s.put .X19 (s.get .X2))))
    (bl : Block.atInstruction call (s.put .X19 (s.get .X2)) =
      .ok (.internal,located textpc%L.writePacked
        ((s.put .X19 (s.get .X2)).put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (first : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (second : call ≠ ImageIndex.pollPC := by decide +kernel)
    (cut : region.cut dst = true := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ Update s t i kind v ∧
      Active (bank w i kind v) env (bank shadow i kind v) loc lines dst t u ∧
      Console.cycle .terminal (gas+82) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let a := (s.put .X19 (s.get .X2)).put .X30 dst.toUInt64.toBitVec
  have link : Frame s a [.X19,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have pos : a.get .X19 = .ofNat 64 (slot i kind) := by simp [a,get_put,dest]
  have fit : slot i kind + byteCount v.kind ≤ 1024 := by
    rw [coerced_kind conv];exact slotBound _ _
  obtain ⟨b,one,hb,kb⟩ := Block.single h.here.rep first move
  obtain ⟨c,two,hc,kc⟩ := Block.single hb second bl
  obtain ⟨g,t,left,wr,_,run⟩ := Entry.Scan.Extended.Packed.writeValue (val.frame link) pos (by omega) gas
  rw [show CPU.returnPC a .X30 = dst by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]] at run
  have update : Update s t i kind v :=
    ⟨⟨input,conv⟩,(wr.weaken (by decide)).before (link.weaken (by decide))⟩
  obtain ⟨u,rep,kept,_,eq⟩ := Block.reaches (region:=region) hc (run.trans (Block.exit cut g t))
  exact ⟨g,t,u,left,update,update.active h rep (kb.trans (kc.trans kept)),
    (Statement.internal_cycle one _).trans ((Statement.internal_cycle two _).trans eq)⟩

end GWBasic.Proofs.Text.Scalar
