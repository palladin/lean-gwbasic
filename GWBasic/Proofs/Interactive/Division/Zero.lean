import GWBasic.Proofs.Interactive.Division.Result

namespace GWBasic.Proofs.Interactive.Entry.Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF (Precision)
open Packed

variable {s : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool}

verify_pc L.divideByZero
verify_pc L.divideByZero_148

private theorem first : Message pc%L.divideByZero_4 pc%L.divideByZero_76
    "Division ".toUTF8.data.toList := by emit_bytes

private theorem last : Message pc%L.divideByZero_76 pc%L.divideByZero_148
    "by zero\r\n".toUTF8.data.toList := by emit_bytes

private theorem zeroMessage : Message pc%L.divideByZero_4 pc%L.divideByZero_148
    "Division by zero\r\n".toUTF8.data.toList :=
  Message.append (xs := "Division ".toUTF8.data.toList) (ys := "by zero\r\n".toUTF8.data.toList) first last

theorem byZero (code : s.get .X15 = widthCode p) (sign : s.get .X3 = signWord neg)
    (lo : n+65 ≤ gas) :
    Outcome s (exec gas pc%L.divideByZero s) n (Spec.divZero p neg) := by
  obtain ⟨j,rfl⟩ := splitGas gas 65
  let a := s.put .X23 (s.get .X3)
  have fa : Frame s a [.X23] := Frame.refl.put (by decide)
  obtain ⟨u,fr,out⟩ := zeroMessage.frame a (j+10)
  have f : Frame s u regs := (fa.weaken (by decide)).trans (fr.weaken (by decide))
  have sg : u.get .X23 = signWord neg := by rw [fr.reg _ (by decide)]; simp [a,get_put,sign]
  obtain ⟨g,t,fuel,run,ft,col,val⟩ := saturate ((fr.reg _ (by decide)).trans ((fa.reg _ (by decide)).trans code)) sg j
  rw [more (step%L.divideByZero_148 _),run] at out
  rw [more (step%L.divideByZero _)]
  exact .zero (g := g) (budget := n) (by omega) ((f.weaken (by decide)).trans ft) col val out

end GWBasic.Proofs.Interactive.Entry.Arithmetic
