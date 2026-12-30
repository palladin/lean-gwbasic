import GWBasic.Proofs.Text.Expression.Symbols.Default

/-! The cursor difference counts every byte of the name before the length is capped at forty. -/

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


verify_text L.nextLetter_40 .. L.nextLetter_52

theorem limit (v : Nat) (small : v < 65536) :
    (!decide ((40 : Word) ≤ .ofNat 64 v) || (BitVec.ofNat 64 v == 40)) = true ↔ v ≤ 40 := by
  rw [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,beq_iff_eq,
    BitVec.le_def,←BitVec.toNat_inj,BitVec.toNat_ofNat]
  change ¬ 40 ≤ v % 2^64 ∨ v % 2^64 = 40 ↔ _
  omega

theorem difference (before : Cursor last (packed (source letter cs xs)) s)
    (cur : Cursor last (packed xs) t) :
    t.get .X4 - s.get .X4 = .ofNat 64 (cs.length+1) ∧ cs.length+1 < 65536 := by
  have bound := before.size
  have pos := before.ptr
  simp only [source,spelling,packedText,List.length_append,bytes,List.length_map,List.length_cons] at bound pos
  have := cur.fits
  rw [cur.ptr,pos,show last - (packed xs).length =
    last - (cs.length+1+(packed xs).length) + (cs.length+1) by omega,BitVec.ofNat_add]
  exact ⟨by rw [BitVec.add_comm,BitVec.add_sub_cancel],by omega⟩

theorem clamp (h : At n textpc%L.nextLetter_36 t m) (sp : Space m.data p)
    (start : Slot m.data (p+32) (s.get .X4))
    (before : Cursor last (packed (source letter cs xs)) s) (cur : Cursor last (packed xs) t)
    (gas : Nat) :
    ∃ g r u, gas ≤ g ∧ Frame t r [.X20] ∧ At n textpc%L.nameSuffix r u ∧
      r.get .X20 = .ofNat 64 (name letter cs).length ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := Calls.one h sp .X20 32 start (gas+4)
  have f : Frame t (t.put .X20 (s.get .X4)) [.X20] := Frame.refl.put (by decide)
  have path := steps% L.nextLetter_40 .. L.nextLetter_48 from (t.put .X20 (s.get .X4))
  obtain ⟨diff,bound⟩ := difference before cur
  have len : (name letter cs).length = min 40 (cs.length+1) := by simp [name,spelling];omega
  simp only [compared_ge,compared_eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,diff] at path
  rw [eb,len]
  by_cases test : cs.length+1 ≤ 40
  · rw [ite_eq_left ((limit _ bound).mpr test)] at path
    obtain ⟨g,u,le,hu,ku,eu⟩ := hb.walk path (gas+1)
    exact ⟨g,_,u,by omega,(f.put (by decide)).cmp,hu,by simp [get_compared,get_put,Nat.min_eq_right test],
      kb.trans ku,eu⟩
  rw [ite_eq_right (mt (limit _ bound).mp test)] at path
  obtain ⟨g,u,le,hu,ku,eu⟩ := hb.walk (extendStep path (textstep%L.nextLetter_52 _)) gas
  exact ⟨g,_,u,le,((f.put (by decide)).cmp.put (by decide)),hu,
    by rw [get_put,ite_eq_left rfl,Nat.min_eq_left (by omega)];rfl,kb.trans ku,eu⟩

end GWBasic.Proofs.Text.Expression.Symbols
