import GWBasic.Proofs.Interactive.Display.Newline
import GWBasic.Proofs.Text.EditErrors

/-! Emit the current program location in decimal, then return to the
text stack-restore instruction. The prompt needs X9, X11 and X24. -/

namespace GWBasic.Proofs.Text.Control.Location

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared encoded splitGas)
open Interactive.Entry.Extended.Diagnostic
open Interactive.Entry.Display (margin)
open Kraken.AArch64 (XReg)

verify_text L.location_40 .. L.location_44

abbrev changes : List XReg := [.X0,.X6,.X13,.X16,.X20,.X21,.X22,.X28,.X30]

theorem in_message : Message textpc%L.location_8 textpc%L.location_40 [32,105,110,32] := by
  emit_text_bytes

variable {s : CPU.State} {n : Nat}

theorem newline (s : CPU.State) (gas : Nat) :
    ∃ t, Frame s t changes ∧ t.get .X13 = 0 ∧
      exec (gas+10) textpc%L.endMessage s = output [13,10] (exec gas textpc%L.ok t) := by
  let a := s.put .X30 textpc%L.ok
  obtain ⟨t,path,fr,zero⟩ := Interactive.Entry.Display.Extended.newline a gas
  have link : CPU.returnPC a .X30 = textpc%L.ok := by
    rw [CPU.returnPC]; unfold a; rw [get_put,ite_eq_left rfl];rfl
  rw [link] at path
  have start : Frame s a changes := Frame.refl.put (by decide)
  exact ⟨t,start.trans (fr.weaken (by decide)),zero,(more (textstep%L.endMessage s)).trans path⟩

theorem number (bound : n ≤ 65529) (value : s.get .X12 = .ofNat 64 n) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t changes ∧ t.get .X13 = 0 ∧
      exec (gas+88) textpc%L.location_40 s =
        output (encoded (toString n)) (output [13,10] (exec g textpc%L.ok t)) := by
  let a := s.put .X16 (s.get .X12)
  have fr : Frame s a changes := Frame.refl.put (by decide)
  have num : a.get .X16 = .ofNat 64 n := by simp [a,get_put,value]
  obtain ⟨g,b,lo,out,saved⟩ := Interactive.Entry.Display.Extended.unsignedCall
    textpc%L.endMessage (gas+10) (by omega) num
  obtain ⟨k,rfl⟩ := splitGas g 10
  obtain ⟨t,last,zero,ending⟩ := newline b k
  refine ⟨k,t,by omega,(fr.trans (saved.weaken (by decide))).trans last,zero,?_⟩
  have path : exec (gas+88) textpc%L.location_40 s =
      output (encoded (toString n)) (exec (k+10) textpc%L.endMessage b) :=
    (more (textstep%L.location_40 s)).trans ((more (textstep%L.location_44 a)).trans out)
  rw [path,ending]

def suffix (n : Nat) := [32,105,110,32] ++ (encoded (toString n) ++ [13,10])

theorem stored (mode : s.get .X24 ≠ 0#64) (bound : n ≤ 65529)
    (value : s.get .X12 = .ofNat 64 n) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t changes ∧ t.get .X13 = 0 ∧
      exec (gas+102) textpc%L.location s = output (suffix n) (exec g textpc%L.ok t) := by
  let v := compared s .X24 0
  have ne : v.equal = false := by simp [v,compared,mode]
  have first : Frame s v changes := Frame.refl.cmp
  obtain ⟨a,fr,printed⟩ := in_message.frame v (gas+88)
  have kept := first.trans (fr.weaken (by decide))
  obtain ⟨g,t,lo,last,zero,rest⟩ := number bound ((kept.reg _ (by decide)).trans value) gas
  refine ⟨g,t,lo,kept.trans last,zero,?_⟩
  rw [more (textstep%L.location _),more (textstep%L.location_4 _),ne,ite_eq_right (by decide)]
  apply printed.trans
  rw [rest,suffix,output,output,output,output,List.foldr_append,List.foldr_append]

end GWBasic.Proofs.Text.Control.Location
