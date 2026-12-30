import GWBasic.Proofs.Text.Expression.Radix.Parse

/-! The two radix fetch sites differ only in their program counters.
After a space both jump to the signed-word conversion. -/

namespace GWBasic.Proofs.Text.Expression.Radix

open Interactive
open Interactive.Entry.Store (Text Printable)
open Interactive.Entry.Flow (splitArgs packed head size)
open Interactive.Entry.Flow.Expression.Radix (Base decode range small)
open Statement (Fragment Cursor)
open Spec (Code Token spaces)
open Record (unpack)
open Screen (Aligned)
open Control (Tail Tokens)

variable {r : Fragment} {xs ys : Code} {cs : List Char} {c : Char} {base : Base} {n : Nat}

open Core AArch64
open Interactive.Entry (Frame located get_put splitGas afterSpaces leading inspect read_put)
open Interactive.Entry.Packed (Holds)
open Interactive.Entry.Flow.Expression.Radix (Acc Decoded)
open Interactive.Entry.Scan.Extended (exec more region)
open Interactive.Entry.Scan.Extended.Flow.Expression.Radix (choose accumulate word positive)
open Kraken.AArch64 (MachineState XReg)
open Statement (Changes)
open Control.Path (nextRegs)
open Control.Reference (keep)

open Interactive.Entry.Scan.Extended.Flow.Expression.Radix.Base (test acc finishPC morePC)

variable {s t : CPU.State} {b : UInt8} {gas last need : Nat} {pc dst : Int64}

verify_text L.basedMore .. L.basedSpace_20
verify_text L.based .. L.prefixSpace_20
verify_text L.integerDigit_24 .. L.integerDigit_24
verify_text L.skipSpace .. L.skipSpace_16

structure Fetch (pc blank : Int64) : Prop where
  read : ∀ g s, exec (g+5) pc s =
    let t := inspect (s.put .X4 (s.get .X4+1))
    exec g (if !t.equal then textpc%L.firstBasedDigit else blank) t
  done : ∀ g s, exec (g+1) blank s =
    exec g textpc%L.skipSpace (s.put .X30 (blank+4).toUInt64.toBitVec)
  exit : ∀ g s, exec (g+1) (blank+4) s = exec g textpc%L.basedEnd s

theorem initialFetch : Fetch textpc%L.skipBase textpc%L.prefixSpace_16 := by
  constructor
  · intro g s
    rw [more (textstep%L.skipBase _)]
    generalize s.put .X4 (s.get .X4+1) = t
    rw [more (textstep%L.prefixSpace _),more (textstep%L.prefixSpace_4 _),
      get_put,ite_eq_left rfl,read_put,more (textstep%L.prefixSpace_8 _),more (textstep%L.prefixSpace_12 _)]
    rfl
  · intro g s; exact more (textstep%L.prefixSpace_16 _)
  · intro g s; exact more (textstep%L.prefixSpace_20 _)

theorem laterFetch : Fetch textpc%L.basedMore textpc%L.basedSpace_16 := by
  constructor
  · intro g s
    rw [more (textstep%L.basedMore _)]
    generalize s.put .X4 (s.get .X4+1) = t
    rw [more (textstep%L.basedSpace _),more (textstep%L.basedSpace_4 _),
      get_put,ite_eq_left rfl,read_put,more (textstep%L.basedSpace_8 _),more (textstep%L.basedSpace_12 _)]
    rfl
  · intro g s; exact more (textstep%L.basedSpace_16 _)
  · intro g s; exact more (textstep%L.basedSpace_20 _)

theorem spacesLoop : SpaceSteps exec := by space_checks more

theorem Fetch.run {blank : Int64} (h : Fetch pc blank)
    (cur : Cursor last (b::packed xs) s) (valid : Tokens xs) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+12+leading (packed xs)*5) pc s =
      exec g (if head xs = 32 then textpc%L.basedEnd else textpc%L.firstBasedDigit) t ∧
      Frame s t nextRegs ∧ Cursor last (packed (spaces xs)) t := by
  let a := inspect (s.put .X4 (s.get .X4+1))
  have fa : Frame s a nextRegs := by unfold a inspect;keep_registers
  have here := (PointerAt.drop cur).cursor
  have eq : a.equal = true ↔ head xs = 32 := by
    change (a.get .X1 == 32) = true ↔ _
    rw [show a.get .X1 = CPU.widen (head xs) from here.head,beq_iff_eq]
    exact Interactive.Entry.Scan.byte_eq (v := 32)
  rw [show gas+12+leading (packed xs)*5 = gas+1+5+leading (packed xs)*5+1+5 by omega,h.read]
  dsimp only
  by_cases space : head xs = 32
  · rw [ite_eq_left space,ite_eq_right (by change ¬(!a.equal) = true;rw [eq.mpr space];decide),h.done]
    let z := a.put .X30 (blank+4).toUInt64.toBitVec
    have fz : Frame a z [.X30] := Frame.refl.put (by decide)
    have ptr : PointerAt last (packed xs) a := ⟨here.fits,here.size,here.data,here.ptr⟩
    obtain ⟨t,ft,atT,path⟩ := runSpaces spacesLoop (ptr.keep fz) (gas+1)
    rw [show CPU.returnPC z .X30 = blank+4 by unfold CPU.returnPC z;rw [get_put,ite_eq_left rfl]] at path
    rw [path,h.exit]
    rw [valid.bytes] at atT
    exact ⟨_,_,Nat.le_refl _,rfl,(fa.trans (fz.weaken (by decide))).trans (ft.weaken (by decide)),atT⟩
  · rw [ite_eq_right space,ite_eq_left (by change (!a.equal) = true;simpa using mt eq.mp space)]
    have trim : spaces xs = xs := by
      cases xs with
      | nil => rfl
      | cons x xs =>
        have ne : x ≠ .char ' ' := by intro e; subst x; exact space rfl
        simp [spaces,ne]
    rw [trim]
    exact ⟨_,_,by omega,rfl,fa,here⟩

end GWBasic.Proofs.Text.Expression.Radix
