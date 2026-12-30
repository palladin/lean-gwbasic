import GWBasic.Proofs.Text.NumericInput.Normalized
import GWBasic.Proofs.Text.Expression.Segment
import GWBasic.Proofs.Interactive.Input.Sign

/-! X6 distinguishes the two INPUT passes from expression evaluation. A negative sign takes one trip through the shared numeric negation code. -/

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Screen (Aligned)
variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value}
open Core
open Entry (Frame get_put get_compared compared compared_eq compared_ge located leading splitGas)
open Entry.Flow.Input (passId passKeep signed atomRegs fieldRegs Field Malformed noneBad)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more nextRegs)
open Kraken.AArch64 (XReg)
variable {s t u : CPU.State} {b : UInt8} {gas last n k : Nat} {pc dst next : Int64}
  {neg : Bool} {rs : List XReg} {field : Field}

verify_text L.atomEnd .. L.atomEnd_8
verify_text L.specialResult .. L.specialResult_8
verify_text L.inputMagnitude .. L.inputMagnitude_12

theorem toMagnitude (pass : passId s) :
    ∃ t, Path 6 textpc%L.atomEnd s textpc%L.inputMagnitude t ∧ Frame s t [.X0] := by
  let a := compared (s.put .X0 64000) .X6 ((s.put .X0 64000).get .X0 <<< 0)
  have first := steps% L.atomEnd .. L.atomEnd_8 from s
  rw [ite_eq_left (by rcases pass with h|h <;> simp [compared_ge,get_put,h])] at first
  have second := steps% L.specialResult .. L.specialResult_8 from a
  rw [ite_eq_left (by rcases pass with h|h <;> simp [a,compared_ge,get_compared,get_put,h])] at second
  have path := first.add second
  refine ⟨_,path,?_⟩
  unfold a
  keep_registers

abbrev negRegs : List XReg := .X5 :: Entry.Scan.Extended.Conversion.negRegs

theorem magnitude (pass : passId s) (held : Holds s v)
    (flag : s.get .X5 = if neg then 1 else 0) :
    ∃ t, Path 375 textpc%L.inputMagnitude s textpc%L.inputValue t ∧
      Frame s t negRegs ∧ Holds t (signed neg v) := by
  let a := compared s .X5 0
  have fa : Frame s a [] := .cmp .refl
  have first := steps% L.inputMagnitude .. L.inputMagnitude_4 from s
  cases neg with
  | false =>
    rw [ite_eq_left (by simp [compared_eq,flag])] at first
    exact ⟨a,first.extend (by decide),fa.weaken (by decide),held.frame fa⟩
  | true =>
    rw [ite_eq_right (by simp [compared_eq,flag])] at first
    let d := a.put .X5 0
    have fd : Frame s d [.X5] := Frame.refl.cmp.put (by decide)
    have begin : Path 4 textpc%L.inputMagnitude s textpc%L.negate d :=
      first.add (steps% L.inputMagnitude_8 .. L.inputMagnitude_12 from a)
    obtain ⟨g,f,_,path,ff,val⟩ := Entry.Scan.Extended.Conversion.negate (held.frame fd) 0
    have call : Path 363 textpc%L.negate d textpc%L.atomEnd f := Path.segment path (by omega)
    obtain ⟨u,back,fu⟩ := toMagnitude (passKeep (passKeep pass fd) ff)
    have zero : u.get .X5 = 0 := by
      rw [fu.reg _ (by decide),ff.reg _ (by decide)]
      simp [d,get_put]
    have finish := steps% L.inputMagnitude .. L.inputMagnitude_4 from u
    rw [ite_eq_left (by simp [compared_eq,zero])] at finish
    have fr : Frame s u negRegs := ((fd.weaken (by decide)).trans
      (ff.weaken (by decide))).trans (fu.weaken (by decide))
    exact ⟨_,((begin.add call).add back).add finish,fr.cmp,
      (val.frame fu).frame (Frame.refl.cmp : Frame u (compared u .X5 0) [])⟩

theorem endAtom (pass : passId s) (held : Holds s v)
    (flag : s.get .X5 = if neg then 1 else 0) :
    ∃ t, Path 381 textpc%L.atomEnd s textpc%L.inputValue t ∧
      Frame s t negRegs ∧ Holds t (signed neg v) := by
  obtain ⟨u,first,fu⟩ := toMagnitude pass
  obtain ⟨t,run,ft,val⟩ := magnitude (passKeep pass fu) (held.frame fu)
    ((fu.reg _ (by decide)).trans flag)
  exact ⟨t,first.add run,(fu.weaken (by decide)).trans ft,val⟩

end GWBasic.Proofs.Text.NumericInput
