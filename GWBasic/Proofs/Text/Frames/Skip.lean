import GWBasic.Proofs.Text.Frames.Token
import GWBasic.Proofs.Text.Expression.Steps

namespace GWBasic.Proofs.Text.Control.Stack

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put compared_eq get_compared)
open Interactive.Entry.Flow (packed head size head_cons)
open Statement (Cursor)
open Spec (Code Token)
open Kraken.AArch64 (XReg)
open Interactive.Entry.Store.Extended (CodeOK width tag_ok)
open Expression (extendStep)
open Expression renaming Path → Steps

variable {s t : CPU.State} {stop : Nat} {xs : Code} {a : Nat} {b : UInt8} {p : Spec.Cursor}
  {v : CPU.State} {x : Token}

/-! Follow skipToken past each complete packed number, even when payload bytes coincide with separators. -/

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

/-! Advance to the next token, preserving the target line and line of origin. -/

abbrev scanRegs : List XReg := [.X30,.X4,.X27,.X1]

theorem skipToken (ok : CodeOK (x::xs)) (cur : Cursor stop (packed (x::xs)) s) (ret : Int64) :
    ∃ t, Steps 11 textpc%L.skipToken (s.put .X30 ret.toUInt64.toBitVec) ret t ∧
      Frame s t scanRegs ∧ Cursor stop (packed xs) t := by
  let a := s.put .X30 ret.toUInt64.toBitVec
  have call : Frame s a [.X30] := Frame.refl.put (by decide)
  have val : a.get .X1 = CPU.widen (head (x::xs)) := (call.reg _ (by decide)).trans cur.head
  rw [head_cons] at val
  obtain ⟨b,step,fr,ptr⟩ := payload val
  have len := cur.size
  have buf := cur.data
  have shape : packed (x::xs) = tokenBytes x ++ packed xs := List.flatMap_cons
  rw [shape,List.length_append] at len
  have pos : stop - (packed (x::xs)).length + (tokenBytes x).length = stop - (packed xs).length := by
    rw [shape,List.length_append];omega
  have eq : b.get .X4 = .ofNat 64 (stop-(packed xs).length) := by
    rw [ptr,call.reg _ (by decide),cur.ptr,← BitVec.ofNat_add]
    rw [(tag_ok ok).2.1] at pos
    exact congrArg (BitVec.ofNat 64) pos
  have data : bytesAt s (stop-(packed xs).length) (packed xs ++ [0]) := by
    rw [←pos]
    rw [shape,List.append_assoc] at buf
    rw [shape]
    exact (bytesAt.append.mp buf).2
  obtain ⟨t,path,ft,next⟩ := token cur.fits (by omega) (data.same (fr.mem.trans call.mem)) eq
  rw [show CPU.returnPC b .X30 = ret by
        unfold CPU.returnPC;rw [fr.reg _ (by decide)];simp [a,get_put]] at path
  exact ⟨t,step.add (show Steps 3 _ _ _ _ from ⟨3,by decide,path⟩),
    ((call.weaken (by decide)).trans (fr.weaken (by decide))).trans (ft.weaken (by decide)),next⟩

end GWBasic.Proofs.Text.Control.Stack
