import GWBasic.Proofs.Text.Expression.Binary.Header

/-! The machine combines two signs only at comparison priority.
The range check is an unsigned subtraction modulo the register width. -/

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


open Interactive.Entry (compared_ge)

verify_text L.priority_24 .. L.priority_64

def combinePC (op : Infix) (first second : UInt8) : Int64 :=
  if level op = 36 ∧ (second = 60 ∨ second = 61 ∨ second = 62) ∧ second ≠ first then
    textpc%L.priority_60 else textpc%L.pushInfix

theorem combine {first : UInt8} (left : s.get .X8 = CPU.widen first)
    (right : s.get .X1 = CPU.widen b) (prio : s.get .X5 = CPU.widen (level op)) :
    ∃ t, Frame s t [.X0] ∧ Path 7 textpc%L.priority_32 s (combinePC op first b) t := by
  let c := compared s .X5 36
  have p := (Path.step (textstep%L.priority_32 s)).add (Path.step (textstep%L.priority_36 c))
  have eq : (!c.equal) = true ↔ level op ≠ 36 := by
    simp only [c,compared_eq,prio,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (Interactive.Entry.Scan.byte_eq (v := 36))
  unfold combinePC
  by_cases rel : level op = 36
  case neg =>
    rw [ite_eq_left (eq.mpr rel)] at p
    rw [ite_eq_right (fun k => rel k.1)]
    exact ⟨c,Frame.refl.cmp,p.extend (by decide)⟩
  rw [ite_eq_right (mt eq.mp (not_not_intro rel))] at p
  let d := c.put .X0 (c.get .X1 - 60)
  let e := compared d .X0 3
  have q := ((p.add (Path.step (textstep%L.priority_40 c))).add (Path.step (textstep%L.priority_44 d))).add
    (Path.step (textstep%L.priority_48 e))
  have test : e.ge = true ↔ ¬ (b = 60 ∨ b = 61 ∨ b = 62) := by
    simp only [e,d,c,compared_ge,get_compared,get_put,ite_true,right]
    exact (by decide +kernel : ∀ b : UInt8, decide (3 ≤ CPU.widen b - 60) = true ↔
      ¬ (b = 60 ∨ b = 61 ∨ b = 62)) b
  have fe : Frame s e [.X0] := (Frame.refl.cmp.put (by decide)).cmp
  by_cases follows : b = 60 ∨ b = 61 ∨ b = 62
  case neg =>
    rw [ite_eq_left (test.mpr follows)] at q
    rw [ite_eq_right (fun k => follows k.2.1)]
    exact ⟨e,fe,q.extend (by decide)⟩
  rw [ite_eq_right (mt test.mp (not_not_intro follows))] at q
  let t := compared e .X1 (e.get .X8 <<< 0)
  have last := (q.add (Path.step (textstep%L.priority_52 e))).add (Path.step (textstep%L.priority_56 t))
  have same : t.equal = true ↔ b = first := by
    simp only [t,compared_eq,BitVec.shiftLeft_zero,fe.reg _ (by decide : XReg.X1 ∉ [XReg.X0]),
      fe.reg _ (by decide : XReg.X8 ∉ [XReg.X0]),right,left,beq_iff_eq]
    exact Interactive.Entry.Scan.byte_eq
  simp only [same] at last
  simp only [rel,follows,true_and,ne_eq,ite_not]
  exact ⟨t,fe.cmp,last⟩

end Binary

end GWBasic.Proofs.Text.Expression
