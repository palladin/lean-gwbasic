import GWBasic.Proofs.Text.Expression.Symbols.Skip
import GWBasic.Proofs.Text.Expression.Symbols.Name

/-! Iterate skipToken until the first nonidentifier byte and retain the exact packed cursor. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}


abbrev scanRegs : List XReg := .X0 :: nextRegs

theorem test (s : CPU.State) (byte : s.get .X1 = CPU.widen b) :
    ∃ t, Frame s t [.X0] ∧ Path 8 textpc%L.nextLetter_4 s
      (if letterByte b then textpc%L.nextLetter else textpc%L.nextLetter_36) t := by
  have a : ∀ b : UInt8,
      (¬ 26 ≤ CPU.widen b - 65 ↔ Defaults.alpha b) ∧
      (¬ 10 ≤ CPU.widen b - 48 ↔ 48 ≤ b.toNat ∧ b.toNat ≤ 57) ∧
      (CPU.widen b = 46 ↔ b = 46) := by decide +kernel
  obtain ⟨letter,digit,point⟩ := a b
  have p := steps% L.nextLetter_4 .. L.nextLetter_12 from s
  simp only [compared_ge,get_put,ite_true,byte,Bool.not_eq_true',decide_eq_false_iff_not,letter] at p
  by_cases alpha : Defaults.alpha b
  · rw [ite_eq_left alpha] at p
    rw [ite_eq_left (show letterByte b from .inl alpha)]
    exact ⟨_,(Frame.refl.put (by decide)).cmp,p.extend (by decide)⟩
  rw [ite_eq_right alpha] at p
  have q := extendStep (extendStep (extendStep p (textstep%L.nextLetter_16 _))
    (textstep%L.nextLetter_20 _)) (textstep%L.nextLetter_24 _)
  simp only [compared_ge,get_put,get_compared,ite_true,reduceCtorEq,ite_false,byte,
    Bool.not_eq_true',decide_eq_false_iff_not,digit] at q
  by_cases dig : 48 ≤ b.toNat ∧ b.toNat ≤ 57
  · rw [ite_eq_left dig] at q
    rw [ite_eq_left (show letterByte b from .inr (.inl dig))]
    exact ⟨_,((Frame.refl.put (by decide)).cmp.put (by decide)).cmp,q.extend (by decide)⟩
  rw [ite_eq_right dig] at q
  have z := extendStep (extendStep q (textstep%L.nextLetter_28 _)) (textstep%L.nextLetter_32 _)
  simp only [compared_eq,get_put,get_compared,reduceCtorEq,ite_false,byte,beq_iff_eq,point] at z
  simp only [letterByte,alpha,dig,false_or]
  exact ⟨_,((Frame.refl.put (by decide)).cmp.put (by decide)).cmp.cmp,z⟩

theorem loop (ok : ∀ d ∈ c::cs, letterByte d.toNat.toUInt8)
    (endByte : ¬letterByte (head xs)) (cur : Cursor last (packed (text (c::cs) xs)) s) :
    ∃ t, Frame s t scanRegs ∧ Cursor last (packed xs) t ∧
      Path (19*(cs.length+1)) textpc%L.nextLetter s textpc%L.nextLetter_36 t := by
  induction cs generalizing s c
  all_goals
    obtain ⟨a,fa,ptr,pa⟩ := skip cur (ok c (by simp))
    obtain ⟨d,fd,pd⟩ := test a ptr.head
    have fr : Frame s d scanRegs := (fa.weaken (by decide)).trans (fd.weaken (by decide))
    have step := pa.add pd
    have cursor := Control.Reference.keep ptr fd
  case nil =>
    change Path 19 _ _ (if letterByte (head xs) then textpc%L.nextLetter else textpc%L.nextLetter_36) d at step
    rw [ite_eq_right endByte] at step
    exact ⟨d,fr,cursor,step⟩
  case cons b bs ih =>
    change Path 19 _ _ (if letterByte b.toNat.toUInt8 then textpc%L.nextLetter else textpc%L.nextLetter_36) d at step
    rw [ite_eq_left (ok b (by simp))] at step
    obtain ⟨t,ft,cur',pt⟩ := ih (s:=d) (c:=b) (fun x mem => ok x (by simp [mem])) cursor
    exact ⟨t,fr.trans ft,cur',(step.add pt).extend (by rw [List.length_cons];omega)⟩

end GWBasic.Proofs.Text.Expression.Symbols
