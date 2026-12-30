import GWBasic.Proofs.Text.Assignment.Bank
import GWBasic.Proofs.Text.Control.SourceAt

/-! The fixed numeric banks end before the stack size byte and both source buffers. Writing a converted scalar preserves the active line and the saved control stack. -/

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

end GWBasic.Proofs.Text.Scalar
