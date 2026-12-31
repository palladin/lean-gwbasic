import GWBasic.Proofs.Text.Assignment.Bank
import GWBasic.Proofs.Text.Control.SourceAt

namespace GWBasic.Proofs.Text.Scalar

open Core AArch64 Interactive
open Control (Active Live SourceAt)
open Entry (Frame get_put located)
open Entry.Packed (Holds)
open Entry.Flow.Assignment (name Write)
open Assignment (bank)
open Kraken.AArch64 (MachineState)
open Spec (NumericType Value)

variable {s t : CPU.State} {i : Fin 26} {kind : NumericType} {pc dst : Int64}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {input v : Value} {r : Statement.Fragment} {last gas : Nat}

/-! The fixed numeric banks end before the stack size byte and both source buffers. Writing a converted scalar preserves the active line and the saved control stack. -/

structure Update (s t : CPU.State) (i : Fin 26) (kind : NumericType) (v : Value) : Prop where
  converted : ∃ input : Value, outcome (input.coerceTo kind) = some v
  write : Write s t i kind v

theorem Update.limits (h : Update s t i kind v) :
    512 ≤ slot i kind ∧ slot i kind + (valueBytes (storageValue v)).length ≤ 876 := by
  obtain ⟨_,conv⟩ := h.converted
  rw [Entry.Packed.size,storageValue_kind,coerced_kind conv]
  cases kind <;> simp only [slot,Entry.Packed.bytes] <;> omega

theorem Update.preserve {a : Nat} {bs : List UInt8} (h : Update s t i kind v)
    (buf : bytesAt s a bs) (lo : 876 ≤ a) (hi : a + bs.length ≤ 65536) : bytesAt t a bs :=
  h.write.preserve (by have := h.limits;omega) buf hi (.inr (Nat.le_trans h.limits.2 lo))

theorem Update.source (h : Update s t i kind v) (src : SourceAt w shadow r s loc lines last) :
    SourceAt (bank w i kind v) (bank shadow i kind v) r t loc lines last := by
  cases src with
  | direct buf =>
    have := Statement.code_bound r.origin
    exact .direct (h.preserve buf (by decide) (by rw [List.length_append,List.length_singleton];omega))
  | stored p b m n =>
    exact .stored ⟨p.source,p.storage⟩ ((h.write.reg _ (by decide)).trans b)
      ((h.write.reg _ (by decide)).trans m) ((h.write.reg _ (by decide)).trans n)

theorem Update.active (h : Update s t i kind v) (a : Active w env shadow loc lines pc s m)
    (rep : Block.Represents (located dst t) u) (high : CPU.PreservesUpper m.data u.data) :
    Active (bank w i kind v) env (bank shadow i kind v) loc lines dst t u := by
  obtain ⟨input,conv⟩ := h.converted
  let sym : Spec.Symbol := ⟨String.singleton (name i kind).name,some kind⟩
  have ty : Assignment.Typed sym (.num v) := .number (input:=input) rfl conv
  obtain ⟨saved,stored⟩ := Assignment.fixed a.saved (sym:=sym) (ty:=kind) rfl ty h.write high
  have live : Live (bank w i kind v) env (bank shadow i kind v) dst t u :=
    ⟨saved,stored a.stored,(h.write.reg _ (by decide)).trans a.limit,rep,
      high.base.trans a.here.base,high.stack.trans a.here.stack,
      (high.memory _ _ (by decide) (by decide)).trans a.here.slot,
      fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  have := h.limits
  exact ⟨live,a.origin.keep (h.write.reg _ (by decide)) (h.write.reg _ (by decide))
      (h.write.reg _ (by decide)),(h.write.reg _ (by decide)).trans a.column,
    (a.frames.transfer (w':=bank w i kind v) (packed:=bank shadow i kind v) rfl rfl).preserve
      (fun buf region => h.write.preserve (by omega) buf (by omega) (by omega))⟩

/-! Specialize the packed write routine to a scalar slot selected in X2. The return address belongs to the calling INPUT or loop handler. -/

open Entry.Scan.Extended (region)
open Entry.Flow.Assignment (slotBound)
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
