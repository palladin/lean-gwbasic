import GWBasic.Proofs.Text.Control.Tokens

/-! The line-number subroutine consumes a digit and all following
spaces, with a five-digit bound checked before each multiplication. -/

namespace GWBasic.Proofs.Text.Control.Reference

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put get_compared compared_ge leading afterSpaces SpaceLoop)
open Interactive.Entry.Flow (packed head size digitValue)
open Interactive.Entry.Reader (digit wide bySub)
open Statement (Cursor Changes)
open Kraken.AArch64 (XReg)
open Spec (Code spaces)

def region : Block.Region where
  cut pc := pc < textpc%L.readLineNumber || pc > textpc%L.lineNumberEnd

noncomputable def exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)


abbrev lineRegs : List XReg := [.X1,.X4,.X5,.X17,.X19,.X27]
abbrev readRegs : List XReg := [.X0,.X20] ++ lineRegs

theorem lineSpace : SpaceLoop exec textpc%L.lineSpace textpc%L.lineLimit := by
  space_steps more (textstep%Interactive.Entry.Extended.Reader.L.lineSpace) (textstep%Interactive.Entry.Extended.Reader.L.lineSpace_4) (textstep%Interactive.Entry.Extended.Reader.L.lineSpace_8)
    (textstep%Interactive.Entry.Extended.Reader.L.lineSpace_12) (textstep%Interactive.Entry.Extended.Reader.L.lineSpace_16) (textstep%Interactive.Entry.Extended.Reader.L.lineSpace_20)

variable {s t : CPU.State} {stop n : Nat} {xs : Code}

theorem keep {rs : List XReg} {bs} (cur : Cursor stop bs s) (fr : Frame s t rs)
    (ptr : XReg.X4 ∉ rs := by decide) (val : XReg.X1 ∉ rs := by decide) : Cursor stop bs t :=
  ⟨cur.fits,cur.size,cur.data.same fr.mem,(fr.reg _ ptr).trans cur.ptr,(fr.reg _ val).trans cur.head⟩

private theorem digitSum (_small : n < 6553) {b : UInt8} (d : digit b) :
    BitVec.ofNat 64 n * 10 + CPU.widen b - 48 = BitVec.ofNat 64 (10*n+(b.toNat-48)) := by
  rw [← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, wide]
  change (2^64 - 48 + (((n % 2^64 * 10) % 2^64 + b.toNat) % 2^64)) % 2^64 =
    (10*n+(b.toNat-48)) % 2^64
  unfold digit at d
  omega

theorem consume (tokens : Tokens xs) (cur : Cursor stop (packed xs) s) (d : digit (head xs))
    (small : n < 6553) (ten : s.get .X0 = 10) (value : s.get .X17 = .ofNat 64 n) (gas : Nat) :
    ∃ t, exec (gas+4+leading (packed xs.tail)*6+4) textpc%L.lineDigit s = exec gas textpc%L.lineLimit t ∧
      Frame s t lineRegs ∧ Cursor stop (packed (spaces xs.tail)) t ∧
      t.get .X17 = .ofNat 64 (10*n+digitValue xs) := by
  obtain ⟨c,ys,rfl,_⟩ := tokens.number d
  let code := Spec.Token.char c :: ys
  have len : (packed ys).length + 1 ≤ stop := cur.size
  have pos : s.get .X4 + 1 = .ofNat 64 (stop - (packed ys).length) := by
    rw [cur.ptr,show stop - (packed ys).length = stop - (packed code).length + 1 by
      change _ = stop - ((packed ys).length + 1) + 1; omega,BitVec.ofNat_add]
    rfl
  have data := (bytesAt.cons.mp cur.data).2
  rw [show stop - (packed code).length + 1 = stop - (packed ys).length by
    change stop - ((packed ys).length + 1) + 1 = _;omega] at data
  have val : s.get .X1 = CPU.widen (head code) := cur.head
  have go : ∃ t, exec (gas+4+leading (packed ys)*6+4) textpc%L.lineDigit s =
      exec (gas+4+leading (packed ys)*6) textpc%L.lineSpace t ∧ Frame s t lineRegs ∧
      t.get .X4 = .ofNat 64 (stop - (packed ys).length) ∧ t.get .X17 = .ofNat 64 (10*n+digitValue code) := by
    rw [more (textstep%Interactive.Entry.Extended.Reader.L.lineDigit _),value,ten,val,more (textstep%Interactive.Entry.Extended.Reader.L.lineDigit_4 _),get_put,ite_eq_left rfl,
      digitSum small d,more (textstep%Interactive.Entry.Extended.Reader.L.lineDigit_8 _),more (textstep%Interactive.Entry.Extended.Reader.L.lineDigit_12 _)]
    refine ⟨_,rfl,?_,?_,?_⟩
    · keep_registers
    all_goals simp only [get_put,ite_true,show XReg.X19 ≠ .X4 by decide,show XReg.X19 ≠ .X17 by decide,
      show XReg.X4 ≠ .X17 by decide,show XReg.X17 ≠ .X4 by decide,ite_false,pos]
    rfl
  obtain ⟨a,read,fr,idx,num⟩ := go
  obtain ⟨t,mem,regs,atPos,first,path⟩ := lineSpace.run (xs := packed ys) (i := stop - (packed ys).length) gas (by have := cur.fits; omega)
    (data.same fr.mem) idx
  have frame : Frame a t Changes := ⟨mem,regs⟩
  have after := Cursor.skip cur.fits (by omega : (packed ys).length ≤ stop)
    (data.same (frame.mem.trans fr.mem)) atPos first
  rw [tokens.tail.bytes] at after
  exact ⟨t,read.trans path,fr.trans (frame.weaken (by decide)),after,
    (frame.reg _ (by decide)).trans num⟩

theorem decideNext (cur : Cursor stop (packed xs) s) (bound : n ≤ 65529)
    (value : s.get .X17 = .ofNat 64 n) (limit : s.get .X20 = 6553) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) textpc%L.lineLimit s =
      exec g (if n < 6553 ∧ digit (head xs) then textpc%L.lineDigit else textpc%L.lineNumberEnd) t ∧
      Frame s t [.X5] := by
  rw [more (textstep%Interactive.Entry.Extended.Reader.L.lineLimit _),BitVec.shiftLeft_zero,more (textstep%Interactive.Entry.Extended.Reader.L.lineLimit_4 _),compared_ge,value,limit]
  have lt : 6553 ≤ BitVec.ofNat 64 n ↔ ¬n < 6553 := by
    rw [BitVec.le_def,BitVec.toNat_ofNat]
    change 6553 ≤ n % 2^64 ↔ _
    omega
  by_cases high : n < 6553
  · rw [ite_eq_right (by rw [decide_eq_true_eq,lt]; omega),more (textstep%Interactive.Entry.Extended.Reader.L.lineLimit_8 _),
      more (textstep%Interactive.Entry.Extended.Reader.L.lineLimit_12 _),more (textstep%Interactive.Entry.Extended.Reader.L.lineLimit_16 _)]
    have val : s.get .X1 = CPU.widen (head xs) := cur.head
    simp only [get_compared,val,compared_ge,get_put,ite_true,Bool.not_eq_true',
      decide_eq_false_iff_not,bySub,Classical.not_not,high,true_and]
    exact ⟨gas,_,Nat.le_refl _,rfl,(Frame.refl.cmp.put (by decide)).cmp⟩
  · rw [ite_eq_left (by rw [decide_eq_true_eq,lt]; omega),ite_eq_right (by omega)]
    exact ⟨_,_,Nat.le_add_right _ _,rfl, Frame.refl.cmp⟩

end GWBasic.Proofs.Text.Control.Reference
