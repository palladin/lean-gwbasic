import GWBasic.Proofs.Text.Expression.Binary.Park

/-! The two bytes below the saved priority identify the operation and the width of the left operand. -/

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

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Binary

open Spec (Op Relation)
open Spec.Expression (infix? Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)
open Interactive.Entry.Flow (head_cons size_cons)
variable {op : Infix} {zs tail : Code} {x y : Token}

open Interactive.Entry (Writes compared compared_eq get_compared get_write byte_widen)
open Control.Path (exec nextRegs)
open Control.Path renaming more → silent
open ImageIndex (opcode codeSize)
variable {i : Nat} {word : Word}

open Interactive.Entry.Packed (width clobbered)
open Interactive.Entry.Packed renaming bytes → byteCount
variable {left right : Datum} {value : Spec.Value}


open Interactive.Entry (read_put)

verify_text L.sumReduce_16 .. L.sumReduce_52

abbrev restoreRegs : List XReg := [.X6,.X8,.X15,.X19,.X27]

theorem readTags (pos : s.get .X6 = .ofNat 64 (n+count left+3))
    (size : s.read (.ofNat 64 (n+count left)) = (count left).toUInt8)
    (oper : s.read (.ofNat 64 (n+count left+1)) = byte op)
    (fit : n+count left+3 ≤ 65536) (gas : Nat) :
    ∃ t, exec (gas+8) textpc%L.sumReduce_16 s = exec gas textpc%L.sumReduce_48 t ∧
      Frame s t restoreRegs ∧ t.get .X6 = .ofNat 64 n ∧ t.get .X19 = .ofNat 64 n ∧
      t.get .X15 = .ofNat 64 (count left) ∧ t.get .X8 = CPU.widen (byte op) := by
  have two : s.get .X6 - 2 = .ofNat 64 (n+count left+1) := by
    rw [pos,show n+count left+3 = n+count left+1+2 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have one : BitVec.ofNat 64 (n+count left+1) - 1 = .ofNat 64 (n+count left) := by
    rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have code : CPU.widen (count left).toUInt8 = .ofNat 64 (count left) := by
    rw [Interactive.Entry.Packed.widen_nat]
    congr 1
    have := (sizes left 0).2
    simp [Nat.toUInt8]
    omega
  have back : BitVec.ofNat 64 (n+count left) - .ofNat 64 (count left) = .ofNat 64 n := by
    rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have fits : n+count left+1 < 65536 := by omega
  have fits' : n+count left < 65536 := by omega
  rw [silent (textstep%L.sumReduce_16 _),
    silent (textstep%L.sumReduce_20 _),
    silent (textstep%L.sumReduce_24 _),
    silent (textstep%L.sumReduce_28 _),
    silent (textstep%L.sumReduce_32 _),
    silent (textstep%L.sumReduce_36 _),
    silent (textstep%L.sumReduce_40 _),
    silent (textstep%L.sumReduce_44 _)]
  simp only [get_put,read_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    two,one,small_mask fits,small_mask fits',size,oper,code,back]
  refine ⟨_,rfl,?_,?_,?_,?_,?_⟩
  · keep_registers
  all_goals simp [get_put]

end Binary

end GWBasic.Proofs.Text.Expression
