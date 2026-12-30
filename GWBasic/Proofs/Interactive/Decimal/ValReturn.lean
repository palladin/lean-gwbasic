import GWBasic.Proofs.Interactive.Decimal.StoreFloat
import GWBasic.Proofs.Interactive.Conversion.Storage

/-! VAL keeps the converted result in registers. X7 directs emitLiteral
to valDone before the token tag store or its payload store. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Decimal.Val

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)

variable {s t : CPU.State} {b : UInt8} {xs out ds : List UInt8}
  {n i gas reserve : Nat} {target : Bool}

open Entry.Packed (Number Storable Holds)
open Spec.MBF (Precision Magnitude)
variable {w : Environment} {prec : Precision} {x : Magnitude} {v : Spec.Value}

theorem deliver (h : Tape w n i xs out false s) (val : Holds s v)
    (sign : s.get .X23 = 0) (fuel : reserve + 4 + allowance xs + 3 ≤ gas) :
    Written w n out xs reserve (v,false) (exec gas textpc%L.emitLiteral s) := by
  obtain ⟨k,rfl⟩ := splitGas gas 3
  scan_pc L.emitLiteral .. L.emitLiteral_8
  rw [ite_eq_left (by simp [compared_eq,get_put,h.mark])]
  let t := compared (s.put .X0 65533) .X7 ((s.put .X0 65533).get .X0 <<< 0)
  have fr : Frame s t [.X0] := (Frame.refl.put (by decide)).cmp
  exact ⟨_,⟨k,t,by omega,(tape_frame h fr).kept,val.frame fr,(fr.reg _ (by decide)).trans sign,rfl⟩,rfl⟩

theorem integer_builder : IntegerBuilder := by
  intro w n i xs out staged s gas reserve num h start low small _ fuel
  obtain ⟨k,rfl⟩ := splitGas gas 6
  scan_pc L.literalDefault_28 .. L.literalDefault_48
  have pos : (reset s).get .X23 = .ofNat 64 (stagingBase + out.length) := by
    simp [reset,get_put,start]
  have next := (((rewind h pos).put .X23 0).put .X15 2).put .X1 28
  have conv : num.toInt16.toInt = (num : Int) := by
    have eq : num.toInt16.toUInt16.toNat = num := Nat.mod_eq_of_lt (by omega : num < 65536)
    rw [Entry.Packed.int16,eq,ite_eq_left small]
  apply deliver next _ (by simp [get_put]) (by omega)
  refine ⟨?_,?_,?_⟩
  · simp [get_put,Spec.Value.negative,Entry.Packed.signWord,Int16.lt_iff_toInt_lt,conv]
  · simp [get_put]
  · simp [reset,get_put,conv,low]

theorem store_float (h : Tape w n i xs out false s) (regs : Number prec x s)
    (ok : Storable prec x) (sign : s.get .X23 = 0)
    (_ : out.length + 9 + 9*xs.length ≤ 4095) (aligned : x.m % 256 = 0)
    (fuel : reserve + 4 + allowance xs + 90 ≤ gas) :
    Written w n out xs reserve (Spec.MBF.pack prec false x, false) (exec gas textpc%L.storeLiteral s) := by
  obtain ⟨k,rfl⟩ := splitGas gas 4
  obtain ⟨g,t,enough,fr,_,run⟩ := float_tag regs.code k
  rw [run]
  have val := Entry.Conversion.packHolds (neg:=false) regs ok aligned (fun _ => rfl) sign
  exact deliver (tape_frame h fr) (val.frame fr) ((fr.reg _ (by decide)).trans sign) (by omega)

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Decimal.Val
