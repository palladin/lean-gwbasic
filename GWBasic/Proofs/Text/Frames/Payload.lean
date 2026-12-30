import GWBasic.Proofs.Text.Frames.Token
import GWBasic.Proofs.Text.Expression.Steps

/-! Follow skipToken past each complete packed number, even when payload bytes coincide with separators. -/

namespace GWBasic.Proofs.Text.Control.Stack

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas encoded read_put compared compared_ge leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}

open Interactive.Entry (Writes)
open Interactive.Entry.Flow.Stack (base count word savedBytes Retains)
open Control.Path (exec more)
open Statement (Rest)
variable {fs : List Spec.Frame} {i j n a cost : Nat} {b : UInt8} {bs : List UInt8}
  {rs : List XReg} {p : Spec.Cursor} {r : Fragment} {v : CPU.State}
variable {f : Spec.Frame} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (mode)
open Interactive.Entry.Flow renaming address → positionOf
variable {row : Nat}
open Spec (Token)
open Interactive.Entry (get_compared)
open Interactive.Entry.Flow (head_cons Shape ContextMode)
open Interactive.Entry.Store.Extended (width tag tag_ok)
open Expression (extendStep)
open Expression renaming Path → Steps
variable {x : Token} {q : ContextMode} {c : Char}

verify_text L.skipToken .. L.skipTokenDouble_8

theorem payload (val : s.get .X1 = CPU.widen b) :
    ∃ t, Steps 8 textpc%L.skipToken s textpc%L.readToken t ∧
      Frame s t [.X4] ∧ t.get .X4 = s.get .X4 + .ofNat 64 (1+width b) := by
  have p := steps% L.skipToken .. L.skipToken_8 from s
  by_cases int : b = 28
  · subst b
    rw [ite_eq_right (by simp [compared_eq,get_put,val,CPU.widen])] at p
    have done := extendStep (extendStep p (textstep%L.skipToken_12 _)) (textstep%L.skipToken_16 _)
    refine ⟨_,done.extend (by decide),?_,?_⟩
    · keep_registers
    simp [get_put,get_compared,BitVec.add_assoc,width]
  rw [ite_eq_left (by simp [compared_eq,get_put,val];exact mt (Entry.Scan.byte_eq (v:=28)).mp int)] at p
  have y := extendStep (extendStep p (textstep%L.skipTokenSingle _)) (textstep%L.skipTokenSingle_4 _)
  by_cases one : b = 29
  · subst b
    rw [ite_eq_right (by simp [compared_eq,get_compared,get_put,val,CPU.widen])] at y
    have done := extendStep (extendStep y (textstep%L.skipTokenSingle_8 _)) (textstep%L.skipTokenSingle_12 _)
    refine ⟨_,done.extend (by decide),?_,?_⟩
    · keep_registers
    simp [get_put,get_compared,BitVec.add_assoc,width]
  rw [ite_eq_left (by simp [compared_eq,get_compared,get_put,val];exact mt (Entry.Scan.byte_eq (v:=29)).mp one)] at y
  have z := extendStep (extendStep y (textstep%L.skipTokenDouble _)) (textstep%L.skipTokenDouble_4 _)
  by_cases two : b = 31
  · subst b
    rw [ite_eq_right (by simp [compared_eq,get_compared,get_put,val,CPU.widen])] at z
    have done := extendStep z (textstep%L.skipTokenDouble_8 _)
    refine ⟨_,done,?_,?_⟩
    · keep_registers
    simp [get_put,get_compared,BitVec.add_assoc,width]
  rw [ite_eq_left (by simp [compared_eq,get_compared,get_put,val];exact mt (Entry.Scan.byte_eq (v:=31)).mp two)] at z
  refine ⟨_,z.extend (by decide),?_,?_⟩
  · keep_registers
  simp [get_compared,get_put,width,int,one,two]

end GWBasic.Proofs.Text.Control.Stack
