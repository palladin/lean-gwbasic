import GWBasic.Proofs.Interactive.Decimal.Suffix
import GWBasic.Proofs.Interactive.Decimal.BuildFloat

/-! VAL enters at decimalStart, including for a standalone decimal point.
It accepts the longest numeric prefix of an arbitrary byte string. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Decimal.Val

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)

variable {s t : CPU.State} {b : UInt8} {xs out ds : List UInt8}
  {n i gas reserve : Nat} {target : Bool}

theorem correct (h : Tape s 65533 i (b :: xs) [] false s)
    (val : s.get .X1 = CPU.widen b) (start : b = 46 ∨ digit b)
    (fuel : reserve + 786432 ≤ gas) :
    Emitted s 65533 [] xs.length reserve (Spec.Tokenizer.decimal false (chars (b :: xs)))
      (exec gas textpc%L.decimalStart s) := by
  have finish : SuffixHandler := suffix_correct ⟨integer_builder,float_builder⟩
  have bound := h.bound
  simp only [capacity,List.length_cons] at bound
  obtain ⟨k,rfl⟩ := splitGas gas 8
  obtain ⟨t,tape,fields,head,run⟩ := init h val k
  rw [run]
  split
  · rename_i dot
    subst b
    have initial : Tape s 65533 i (46 :: xs) ([] ++ stage none []) false t := by
      simpa [stage,strip] using tape
    exact fraction (gas:=k) (rest:=46 :: xs) @finish initial fields rfl rfl
      (Nat.le_refl _) (by simp;omega) (by unfold allowance;omega)
  · rename_i ne
    have d := start.resolve_left ne
    obtain ⟨j,rfl⟩ := splitGas k 37
    have initial : Tape s 65533 i (b :: xs) ([] ++ stage none []) false t := by
      simpa [stage,strip] using tape
    obtain ⟨g,u,spare,step,next,regs,mark⟩ := read_digit initial fields d head j
    obtain ⟨more,rest,p,l,q,digitText,_,len,left,gap,final,go⟩ :=
      (mantissa [] none).run next regs mark (gas:=g) (reserve+4+3024*xs.length+2910) (by omega)
    rw [step,go]
    exact after_whole (whole:=b::more) @finish gap final (digits_cons d digitText)
      (by omega) (by simp;omega) (by unfold allowance;omega)

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Decimal.Val
