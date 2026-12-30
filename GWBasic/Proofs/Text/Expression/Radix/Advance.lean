import GWBasic.Proofs.Text.Expression.Radix.Fetch

/-! Advance one digit and return to the correct comparison site. -/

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

def resumePC (base : Base) (xs : Code) :=
  if base ≠ .decimal ∧ head xs = 32 then textpc%L.basedEnd else test base

theorem Span.notBlank (span : Span base (c::cs) xs) : head (seq (c::cs) xs) ≠ 32 := by
  obtain ⟨_,_,digit,_⟩ := span.first
  have bounds := range digit
  intro eq;rw [eq] at bounds;contradiction

theorem Span.back (span : Span base (c::cs) xs) : resumePC base (seq (c::cs) xs) = test base := by
  simp [resumePC,span.notBlank]

theorem Span.cost (span : Span base (c::cs) xs) : leading (packed (seq (c::cs) xs)) = 0 := by
  have ne : c.toNat.toUInt8 ≠ 32 := span.notBlank
  change leading (c.toNat.toUInt8 :: packed (seq cs xs)) = 0
  simp [leading,ne]

theorem advance (base : Base) (cur : Cursor last (b::packed xs) s) (valid : Tokens xs) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+12+leading (packed xs)*5) (morePC base) s =
      exec g (resumePC base xs) t ∧ Frame s t nextRegs ∧ Cursor last (packed (spaces xs)) t := by
  by_cases dec : base = .decimal
  case neg =>
    have eq : morePC base = textpc%L.basedMore ∧
        resumePC base xs = (if head xs = 32 then textpc%L.basedEnd else textpc%L.firstBasedDigit) := by
      cases base <;> first | contradiction | simp [morePC,resumePC,test]
    rw [eq.1,eq.2]
    exact laterFetch.run cur valid gas
  subst base
  let a := s.put .X30 textpc%L.integerDigit_28
  let u := a.put .X4 (a.get .X4+1)
  have f : Frame s a [.X30] := Frame.refl.put (by decide)
  have fu : Frame s u nextRegs := (f.weaken (by decide)).put (by decide)
  have link : CPU.returnPC u .X30 = textpc%L.integerDigit_28 := by
    simp [u,a,CPU.returnPC,get_put];rfl
  obtain ⟨t,ft,atT,path⟩ := runSpaces spacesLoop (PointerAt.drop (keep cur f)) (gas+5)
  rw [link] at path
  rw [valid.bytes] at atT
  rw [show gas+12+leading (packed xs)*5 = gas+5+5+leading (packed xs)*5+1+1 by omega,
    morePC,more (textstep%L.integerDigit_24 s),more (textstep%Control.Path.L.nextChar a),path]
  exact ⟨_,_,by omega,rfl,fu.trans (ft.weaken (by decide)),atT⟩

theorem signed (a : Acc base n s) (fit : n < base.limit) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+9) (finishPC base) s = exec g textpc%L.atomEnd t ∧
      Frame s t [.X0,.X17,.X20,.X23] ∧ Holds t (.integer n.toInt16) := by
  by_cases dec : base = .decimal
  · subst base;exact ⟨_,_,by omega,rfl,.refl,positive a fit⟩
  have pc : finishPC base = textpc%L.basedEnd ∧ base.limit = 65536 := by
    cases base <;> first | contradiction | decide
  rw [pc.1]
  exact word a (by omega) gas

end GWBasic.Proofs.Text.Expression.Radix
