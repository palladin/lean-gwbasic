import GWBasic.Proofs.Text.Expression.StackMemory
import GWBasic.Proofs.Text.Expression.Skip

/-! A sign, an opening parenthesis or a conversion width occupies
one byte on the operator stack. The lookahead is refreshed from X4
even when the caller has substituted the width for the '(' byte. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}


open Interactive.Entry (Scratch get_write byte_widen)
open Control.Path (exec more nextRegs)
variable {st : Stack} {b : UInt8} {next : Int64}

namespace Stack

verify_text L.pushOperator .. L.unaryNext_4

theorem writeOp (top : s.get .X6 = .ofNat 64 n) (fit : n < 65536)
    (val : s.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ t, exec (gas+3) textpc%L.pushOperator s = exec gas textpc%L.unaryNext t ∧
      Frame (s.write (.ofNat 64 n) b) t [.X6,.X27] ∧ t.get .X6 = .ofNat 64 (n+1) := by
  rw [more (textstep%L.pushOperator _),more (textstep%L.pushOperator_4 _),
    more (textstep%L.pushOperator_8 _)]
  simp only [get_put, ite_true, get_write, top, small_mask fit, val, byte_widen, reduceCtorEq, ite_false]
  refine ⟨_, rfl, ?_, ?_⟩
  · have fr : Frame (s.write (.ofNat 64 n) b) ((s.put .X27 (.ofNat 64 n)).write (.ofNat 64 n) b)
        [.X6,.X27] := ⟨rfl, (Frame.refl.put (s := s) (r := .X27) (by decide : XReg.X27 ∈ [XReg.X6,.X27])).reg⟩
    exact fr.put (by decide)
  · rw [get_put, ite_eq_left rfl, BitVec.ofNat_add]; rfl

variable {bs : List UInt8} {tag : UInt8}

theorem advance (h : PointerAt last (tag::packed xs) s) (valid : Tokens xs) (gas : Nat) :
    ∃ t, Frame s t nextRegs ∧ Cursor last (packed (spaces xs)) t ∧
      exec (gas+1+5+leading (packed xs)*5+2) textpc%L.unaryNext s = exec gas textpc%L.unary t := by
  let a := s.put .X30 (textpc%L.unaryNext_4).toUInt64.toBitVec
  let b := a.put .X4 (a.get .X4 + 1)
  have f : Frame s a nextRegs := Frame.refl.put (by decide)
  have fb : Frame s b nextRegs := f.put (by decide)
  have cur : PointerAt last (packed xs) b := by
    have le := h.size
    rw [List.length_cons] at le
    have eq : last - (tag::packed xs).length + 1 = last - (packed xs).length := by
      rw [List.length_cons];omega
    refine ⟨h.fits,by omega,?_,?_⟩
    · rw [←eq];exact (bytesAt.cons.mp h.data).2.same fb.mem
    · unfold b a
      rw [get_put,ite_eq_left rfl,get_put,ite_eq_right (by decide),h.ptr,←eq,BitVec.ofNat_add];rfl
  obtain ⟨t,ft,ptr,run⟩ := cur.skip (gas+1)
  have link : CPU.returnPC b .X30 = textpc%L.unaryNext_4 := by
    simp [CPU.returnPC,b,a,get_put];rfl
  rw [link] at run
  rw [valid.bytes] at ptr
  refine ⟨t,fb.trans (ft.weaken (by decide)),ptr,?_⟩
  rw [more (textstep%L.unaryNext _),more (textstep%Control.Path.L.nextChar _)]
  exact run.trans (more (textstep%L.unaryNext_4 t))

end Stack

end GWBasic.Proofs.Text.Expression
