import GWBasic.Proofs.Text.NumericInput.Atom

/-! The field reader accepts optional signs on numeric literals. A sign immediately before a radix prefix requests a new row. -/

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
open Entry.Flow.Input (atom radix)
open Expression.Temps (Init)
open Entry.Flow (head_cons)
open Entry.Store (tag)

open Entry.Flow.Input (unsignedSpec signedSpec testRadix)
open Entry.Flow (head_char)

verify_text L.inputField_40 .. L.fieldSign_16

private def tests : List Entry.Test.Case :=
  [⟨.eq,11,textpc%L.redoInput⟩,⟨.eq,12,textpc%L.redoInput⟩]

private theorem checks : Entry.Test.Checks exec .X1 textpc%L.fieldAtom textpc%L.fieldSign_4 tests := by
  text_chain L.fieldSign_4 to L.fieldAtom

private theorem afterSign (h : Normalized (.char c::xs)) (cur : Cursor last (packed (.char c::xs)) s)
    (pass : passId s) (flag : s.get .X5 = if neg then 1 else 0)
    (which : c = if neg then '-' else '+') :
    Reading (470 + cost (.char c::xs)) last textpc%L.fieldSign s (Spec.field (unpack (.char c::xs))) := by
  have tail := h.punct (by rw [which];cases neg <;> decide)
  have read : spaces (unpack (.char c::xs)) = .char c :: unpack xs := by
    rw [h.source,which];cases neg <;> rfl
  rw [signedSpec read which,tail.source]
  obtain ⟨a,step,fa,atA⟩ := advance (dst:=textpc%L.fieldSign_4) (b:=c.toNat.toUInt8) tail cur
    (textstep%L.fieldSign s)
  obtain ⟨t,ft,run⟩ := Path.test checks a
  have eq : ∀ b : UInt8, Entry.Test.select textpc%L.fieldAtom (CPU.widen b) tests =
      (if b = 11 ∨ b = 12 then textpc%L.redoInput else textpc%L.fieldAtom) := by decide +kernel
  change Path 4 _ _ (Entry.Test.select _ _ tests) _ at run
  simp only [atA.head,show (packed xs).headD 0 = head xs by rfl,eq,←tail.tokens.symbol 11,
    ←tail.tokens.symbol 12,testRadix tail.tokens.ascii] at run
  have f := fa.trans (ft.weaken (by decide))
  split
  · rename_i yes
    rw [ite_eq_left yes] at run
    exact .bad ((step.add run).extend (by omega)) (f.weaken (by decide)) noneBad
  · rename_i no
    rw [ite_eq_right no] at run
    exact (readAtom tail (atA.keep ft) (passKeep pass f) ((f.reg _ (by decide)).trans flag)
      (fun r => False.elim (no r))).before (step.add run) f (by have := cost_tail (.char c) xs;omega)

theorem readField (h : Normalized xs) (cur : Cursor last (packed xs) s) (pass : passId s) :
    Reading (476 + cost xs) last textpc%L.inputField_40 s (Spec.field (unpack xs)) := by
  let a := compared (s.put .X5 0) .X1 43
  have fa : Frame s a [.X5] := (Frame.refl.put (by decide)).cmp
  have first : a.equal = true ↔ head xs = 43 := by
    simp only [a,compared_eq,get_put,reduceCtorEq,ite_false,cur.head,beq_iff_eq]
    exact Entry.Scan.byte_eq (b:=head xs) (v:=43)
  have check := steps% L.inputField_40 .. L.inputField_48 from s
  by_cases plus : head xs = 43
  · rw [ite_eq_left (first.mpr plus)] at check
    obtain ⟨ys,rfl⟩ := Control.Path.symbol h.tokens plus
    exact (afterSign (neg:=false) (c:=Char.ofNat (43:UInt8).toNat) h (keep cur fa) (passKeep pass fa)
      (by simp [a,get_compared,get_put]) rfl).before check fa (by omega)
  rw [ite_eq_right (mt first.mp plus)] at check
  let b := compared a .X1 45
  have fb : Frame s b [.X5] := fa.cmp
  have second : b.equal = true ↔ head xs = 45 := by
    simp only [b,compared_eq,fa.reg .X1 (by decide),cur.head,beq_iff_eq]
    exact Entry.Scan.byte_eq (b:=head xs) (v:=45)
  have test := steps% L.inputField_52 .. L.inputField_56 from a
  by_cases minus : head xs = 45
  · have no : ¬(!b.equal) = true := by rw [second.mpr minus];decide
    rw [ite_eq_right no] at test
    have take := extendStep (check.add test) (textstep%L.inputField_60 b)
    have fc : Frame s (b.put .X5 1) [.X5] := fb.put (by decide)
    obtain ⟨ys,rfl⟩ := Control.Path.symbol h.tokens minus
    exact (afterSign (neg:=true) (c:=Char.ofNat (45:UInt8).toNat) h (keep cur fc) (passKeep pass fc)
      (by simp [get_put]) rfl).before take fc (by omega)
  have yes : (!b.equal) = true := by simp [Bool.eq_false_iff,second,minus]
  rw [ite_eq_left yes] at test
  have plain := mt (h.tokens.symbol 43).mp plus
  have pos := mt (h.tokens.symbol 45).mp minus
  rw [head_char (b:=43) h.tokens.ascii (by decide) (by decide)] at plain
  rw [head_char (b:=45) h.tokens.ascii (by decide) (by decide)] at pos
  rw [unsignedSpec (by rw [h.source];exact plain) (by rw [h.source];exact pos),h.source]
  exact (readAtom (neg:=false) h (keep cur fb) (passKeep pass fb)
    (by simp [b,a,get_compared,get_put]) (fun _ => rfl)).before (check.add test) fb (by omega)

end GWBasic.Proofs.Text.NumericInput
