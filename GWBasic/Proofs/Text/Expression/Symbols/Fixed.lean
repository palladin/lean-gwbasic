import GWBasic.Proofs.Text.Expression.Symbols.Location
import GWBasic.Proofs.Text.Expression.Binary.Indexed

/-! Calculate an address in one of the three fixed numeric banks for A through Z. -/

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

open Interactive.Entry (leading)
variable {ctx : Context st dst ret}

open Temps (skipCost)
open Spec.Expression (indices closing)
variable {ptr : Nat} {done : Action.Done (List Nat × Code)}


open Entry.Packed (width)
verify_text L.skipNameSpace_48 .. L.fixedSlot_4

theorem fixedPath (k : NumericType)
    (byte : s.get .X20 = CPU.widen (initial letter).toNat.toUInt8)
    (typed : s.get .X15 = width k) :
    ∃ t, Frame s t [.X19,.X20] ∧ t.get .X19 = .ofNat 64 (slot letter k) ∧
      Path 10 textpc%L.skipNameSpace_48 s textpc%L.nameResolved t := by
  have sub : s.get .X20 - 65 = .ofNat 64 letter.val := by
    rw [byte]
    exact (by decide +kernel : ∀ j : Fin 26, CPU.widen (initial j).toNat.toUInt8 - 65 = .ofNat 64 j.val) letter
  have p := steps% L.skipNameSpace_48 .. L.skipNameSpace_60 from s
  simp only [compared_eq,get_put,reduceCtorEq,ite_false,typed,sub] at p
  cases k
  case integer =>
    rw [ite_eq_left (by decide)] at p
    have path := extendStep (extendStep p (textstep%L.fixedSlot _)) (textstep%L.fixedSlot_4 _)
    refine ⟨_,by keep_registers,?_,path.extend (by decide)⟩
    simp only [get_put,ite_true,get_compared,reduceCtorEq,ite_false,typed]
    generalize letter = l
    revert l;decide +kernel
  all_goals
    rw [ite_eq_right (by decide)] at p
    have q := extendStep (extendStep (extendStep p (textstep%L.skipNameSpace_64 _))
      (textstep%L.skipNameSpace_68 _)) (textstep%L.skipNameSpace_72 _)
    simp only [compared_eq,get_put,reduceCtorEq,ite_false,get_compared,typed] at q
  case single =>
    rw [ite_eq_left (by decide)] at q
    have path := extendStep (extendStep q (textstep%L.fixedSlot _)) (textstep%L.fixedSlot_4 _)
    refine ⟨_,by keep_registers,?_,path.extend (by decide)⟩
    simp only [get_put,ite_true,get_compared,reduceCtorEq,ite_false,typed]
    generalize letter = l
    revert l;decide +kernel
  case double =>
    rw [ite_eq_right (by decide)] at q
    have path := extendStep (extendStep (extendStep q (textstep%L.skipNameSpace_76 _))
      (textstep%L.fixedSlot _)) (textstep%L.fixedSlot_4 _)
    refine ⟨_,by keep_registers,?_,path.extend (by decide)⟩
    simp only [get_put,ite_true,get_compared,reduceCtorEq,ite_false,typed]
    generalize letter = l
    revert l;decide +kernel

end GWBasic.Proofs.Text.Expression.Symbols
