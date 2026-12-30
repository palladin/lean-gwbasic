import GWBasic.Proofs.Text.Expression.Symbols.Heap.Key

/-! Check the physical type, scalar or array flag, and length tests before comparing characters. -/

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

namespace Heap

open Spec (Binding)
open Variables (contains occupied entries entry chars view)
open ImageIndex (opcode codeSize)
variable {row : Binding} {older rows : List Binding} {x y : Word} {ptr off : Nat}


verify_text L.matchSymbol .. L.matchSymbol
verify_text L.matchSymbol_12 .. L.matchSymbol_16
verify_text L.matchSymbol_24 .. L.matchScalar
verify_text L.matchName_4 .. L.matchName_16

abbrev rankPC : Int64 := textpc%L.matchSymbol_20
abbrev sizePC : Int64 := textpc%L.matchName
abbrev lettersPC : Int64 := textpc%L.matchName_12

theorem typeTest (value : s.get .X0 = tag row.name.kind) (ty : s.get .X15 = tag sym.kind) :
    ∃ t, Frame s t [] ∧ Path 2 textpc%L.matchSymbol_12 s
      (if tag row.name.kind = tag sym.kind then rankPC else miss) t := by
  have p := steps% L.matchSymbol_12 .. L.matchSymbol_16 from s
  refine ⟨compared s .X0 (s.get .X15 <<< (0:Nat)),Frame.refl.cmp,?_⟩
  simpa [compared_eq,ty,value,rankPC,miss] using p

theorem sizeTest (value : s.get .X0 = .ofNat 64 i) (len : s.get .X8 = .ofNat 64 j)
    (li : i ≤ 40) (lj : j ≤ 40) :
    ∃ t, Frame s t [] ∧ Path 2 textpc%L.matchName_4 s (if i=j then lettersPC else miss) t := by
  have p := steps% L.matchName_4 .. L.matchName_8 from s
  refine ⟨compared s .X0 (s.get .X8 <<< (0:Nat)),Frame.refl.cmp,?_⟩
  simpa [compared_eq,len,value,widthEq i j li lj,lettersPC,miss] using p

theorem arrayTest (value : s.get .X0 = .ofNat 64 i) (count : s.get .X7 = .ofNat 64 j)
    (li : i ≤ 2) (lj : j ≤ 2) :
    Path 3 textpc%L.matchSymbol_24 s (if (i=0 ↔ j=0) then sizePC else miss) s := by
  have step := Path.step (textstep%L.matchSymbol_24 s)
  have a : (s.get .X0 = 0) ↔ i=0 := by rw [value];exact widthEq i 0 (by omega) (by decide)
  have b : (s.get .X7 = 0) ↔ j=0 := by rw [count];exact widthEq j 0 (by omega) (by decide)
  by_cases left : i=0
  · rw [ite_eq_left (beq_iff_eq.mpr (a.mpr left))] at step
    have q := extendStep step (textstep%L.matchScalar _)
    apply Path.extend (n:=2) _ (by decide)
    simp only [left,true_iff,←b]
    simpa [miss,sizePC] using q
  rw [ite_eq_right (mt beq_iff_eq.mp (mt a.mp left))] at step
  have q := extendStep step (textstep%L.matchSymbol_28 _)
  by_cases right : j=0
  · rw [ite_eq_left (beq_iff_eq.mpr (b.mpr right))] at q
    simp only [left,right,iff_true,↓reduceIte]
    exact q.extend (by decide)
  rw [ite_eq_right (mt beq_iff_eq.mp (mt b.mp right))] at q
  simp only [left,right,iff_self,↓reduceIte]
  exact extendStep q (textstep%L.matchSymbol_32 _)

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
