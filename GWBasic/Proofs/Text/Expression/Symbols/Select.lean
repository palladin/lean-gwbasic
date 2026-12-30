import GWBasic.Proofs.Text.Expression.Symbols.Width
import GWBasic.Proofs.Text.Expression.Skip

/-! Verify the four explicit type suffixes and the fallthrough to the default type. -/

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

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}


verify_text L.nameSuffix_4 .. L.eatSuffix

abbrev suffixPC (b : UInt8) : Int64 := if explicit b then textpc%L.eatSuffix else textpc%L.skipNameSpace

theorem dispatch (k : NumericType) (tagged : s.get .X15 = Entry.Packed.width k)
    (byte : s.get .X1 = CPU.widen b) :
    ∃ t, Frame s t [.X15] ∧ t.get .X15 = tag (kind k b) ∧
      Path 9 textpc%L.nameSuffix_4 s (suffixPC b) t := by
  have eq : ∀ b : UInt8,
      (CPU.widen b = 36 ↔ b = 36) ∧ (CPU.widen b = 37 ↔ b = 37) ∧
      (CPU.widen b = 35 ↔ b = 35) ∧ (CPU.widen b = 33 ↔ b = 33) := by decide +kernel
  obtain ⟨dollar,percent,hash,bang⟩ := eq b
  have p0 := steps% L.nameSuffix_4 .. L.nameSuffix_8 from s
  simp only [compared_eq,byte,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,dollar] at p0
  by_cases h0 : b = 36
  · rw [ite_eq_right (fun ne => ne h0)] at p0
    have path := extendStep (extendStep p0 (textstep%L.nameSuffix_12 _)) (textstep%L.nameSuffix_16 _)
    subst b
    exact ⟨_,Frame.refl.cmp.put (by decide),by rw [get_put,ite_eq_left rfl];rfl,
      path.extend (by decide)⟩
  rw [ite_eq_left h0] at p0
  have p1 := extendStep (extendStep p0 (textstep%L.nameInteger _)) (textstep%L.nameInteger_4 _)
  simp only [compared_eq,get_compared,byte,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,percent] at p1
  by_cases h1 : b = 37
  · rw [ite_eq_right (fun ne => ne h1)] at p1
    have path := extendStep (extendStep p1 (textstep%L.nameInteger_8 _)) (textstep%L.nameInteger_12 _)
    subst b
    exact ⟨_,Frame.refl.cmp.cmp.put (by decide),by rw [get_put,ite_eq_left rfl];rfl,
      path.extend (by decide)⟩
  rw [ite_eq_left h1] at p1
  have p2 := extendStep (extendStep p1 (textstep%L.nameDouble _)) (textstep%L.nameDouble_4 _)
  simp only [compared_eq,get_compared,byte,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,hash] at p2
  by_cases h2 : b = 35
  · rw [ite_eq_right (fun ne => ne h2)] at p2
    have path := extendStep (extendStep p2 (textstep%L.nameDouble_8 _)) (textstep%L.nameDouble_12 _)
    subst b
    exact ⟨_,Frame.refl.cmp.cmp.cmp.put (by decide),by rw [get_put,ite_eq_left rfl];rfl,
      path.extend (by decide)⟩
  rw [ite_eq_left h2] at p2
  have p3 := extendStep (extendStep p2 (textstep%L.nameSingle _)) (textstep%L.nameSingle_4 _)
  simp only [compared_eq,get_compared,byte,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,bang] at p3
  by_cases h3 : b = 33
  · rw [ite_eq_right (fun ne => ne h3)] at p3
    have path := extendStep p3 (textstep%L.nameSingle_8 _)
    subst b
    exact ⟨_,Frame.refl.cmp.cmp.cmp.cmp.put (by decide),by rw [get_put,ite_eq_left rfl];rfl,
      path.extend (by decide)⟩
  rw [ite_eq_left h3] at p3
  have no : explicit b = false := Bool.eq_false_iff.mpr (fun e => by have := (suffixByte b).mp e;simp [h0,h1,h2,h3] at this)
  simp only [suffixPC,no,Bool.false_eq_true,ite_false,kind,h0,h1,h2,h3]
  exact ⟨_,Frame.refl.cmp.cmp.cmp.cmp,by simp only [get_compared,tagged,tag],p3.extend (by decide)⟩

end GWBasic.Proofs.Text.Expression.Symbols
