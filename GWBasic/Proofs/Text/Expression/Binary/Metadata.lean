import GWBasic.Proofs.Text.Expression.Binary.Write

/-! After writing the width, the machine advances past one or two
operator characters. The last two stores commit the operator and its level. -/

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


verify_text L.priority_8 .. L.priority_20
verify_text L.pushInfix .. L.pushInfix_44

abbrev tagRegs : List XReg := [.X6,.X15,.X23,.X17,.X14,.X27]


private def putByte (s : CPU.State) (r : XReg) :=
  let addr := mask (s.get .X6)
  ((s.put .X27 addr).write addr (CPU.byte (s.get r))).put .X6 (s.get .X6 + 1)

private theorem store (pos : s.get .X6 = .ofNat 64 n) (fits : n < 65536) (r : XReg) :
    Writes s (putByte s r) n [CPU.byte (s.get r)] [.X6,.X27] ∧
      (putByte s r).get .X6 = .ofNat 64 (n+1) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [putByte,pos,small_mask fits]; rfl
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hq
    simp [putByte,get_put,get_write,Ne.symm hq.1,Ne.symm hq.2]
  · simp [putByte,get_put,pos,BitVec.ofNat_add]

/-- Last part of pushing an operator. X19 addresses the size byte,
X8 is the combined operator and X5 its precedence. -/
theorem pushInfix (pos : s.get .X19 = .ofNat 64 n) (fits : n+3 ≤ 65536)
    (oper : s.get .X8 = CPU.widen (byte op)) (prio : s.get .X5 = CPU.widen (level op)) (gas : Nat) :
    ∃ t, exec (gas+12) textpc%L.pushInfix s = exec gas textpc%L.unary t ∧
      Writes s t (n+1) [byte op,level op] tagRegs ∧
      t.get .X6 = .ofNat 64 (n+3) ∧ Init t := by
  let a := s.put .X6 (s.get .X19 + 1)
  have fr : Frame s a [.X6] := Frame.refl.put (by decide)
  have ptr : a.get .X6 = .ofNat 64 (n+1) := by simp [a,get_put,pos,BitVec.ofNat_add]
  obtain ⟨first,r1⟩ := store ptr (by omega) .X8
  obtain ⟨second,r2⟩ := store r1 (by omega) .X5
  let b := putByte (putByte a .X8) .X5
  let t := (((b.put .X17 0).put .X23 0).put .X15 2).put .X14 0
  have kept : Frame b t [.X17,.X23,.X15,.X14] := by unfold t; keep_registers
  rw [first.reg _ (by decide), fr.reg _ (by decide), prio, byte_widen] at second
  rw [fr.reg _ (by decide), oper, byte_widen] at first
  have wr : Writes a b (n+1) [byte op,level op] [.X6,.X27] := first.join second
  refine ⟨t,?_,((wr.weaken (by decide)).before (fr.weaken (by decide))).after
    (kept.weaken (by decide)),(kept.reg _ (by decide)).trans r2,?_⟩
  · rw [silent (textstep%L.pushInfix _),
    silent (textstep%L.pushInfix_4 _),
    silent (textstep%L.pushInfix_8 _),
    silent (textstep%L.pushInfix_12 _),
    silent (textstep%L.pushInfix_16 _),
    silent (textstep%L.pushInfix_20 _),
    silent (textstep%L.pushInfix_24 _),
    silent (textstep%L.pushInfix_28 _),
    silent (textstep%L.pushInfix_32 _),
    silent (textstep%L.pushInfix_36 _),
    silent (textstep%L.pushInfix_40 _),
    silent (textstep%L.pushInfix_44 _)]
    simp only [t,b,a,putByte,get_put,get_write,ite_true,reduceCtorEq,ite_false]
  · constructor <;> simp [t,get_put]

theorem widthTag {k : UInt8} (pos : s.get .X19 = .ofNat 64 n)
    (fits : n < 65536) (code : CPU.byte (s.get .X15) = k) (gas : Nat) :
    ∃ t, exec (gas+2) textpc%L.priority_16 s = exec gas textpc%L.priority_24 t ∧
      Writes s t n [k] [.X27] := by
  rw [silent (textstep%L.priority_16 _), silent (textstep%L.priority_20 _),
    get_put, ite_eq_left rfl, get_put, ite_eq_right (by decide), pos, small_mask fits,
    code]
  refine ⟨_,rfl,rfl,?_⟩
  intro r hr
  simp only [List.mem_singleton] at hr
  simp [get_put,get_write,Ne.symm hr]


end Binary

end GWBasic.Proofs.Text.Expression
