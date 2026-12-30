import GWBasic.Proofs.Text.Expression.Symbols.Indexed

/-! Only an unsubscripted single-letter number occupies a fixed scalar slot. -/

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


verify_text L.skipNameSpace_8 .. L.skipNameSpace_36

theorem bracket (h : Top w env shadow r loc lines last target st n xs textpc%L.skipNameSpace_8 s m)
    (gas : Nat) :
    ∃ t u, Frame s t [.X7] ∧ Top w env shadow r loc lines last target st n xs
      (if head xs = 40 then textpc%L.indexedName else textpc%L.skipNameSpace_20) t u ∧
      t.get .X7 = 0 ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := compared (s.put .X7 0) .X1 40
  have fr : Frame s t [.X7] := (Frame.refl.put (by decide)).cmp
  have value : s.get .X1 = CPU.widen (head xs) := h.cursor.head
  have test : t.equal = true ↔ head xs = 40 := by
    simp only [t,compared_eq,get_put,reduceCtorEq,ite_false,value,beq_iff_eq]
    exact (show CPU.widen (head xs) = CPU.widen 40 ↔ head xs = 40 from Entry.Scan.byte_eq)
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.skipNameSpace_8 _) (gas+2)
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.skipNameSpace_12 _) (gas+1)
  obtain ⟨u,hu,ku,eu⟩ := hd.step (textstep%L.skipNameSpace_16 t) gas
  simp only [test] at hu
  exact ⟨t,u,fr,h.move fr hu (kb.trans (kd.trans ku)),by simp [t,get_compared,get_put],
    eb.trans (ed.trans eu)⟩

def scalarPC (s : Symbol) (dim : Bool) : Int64 :=
  if dim then textpc%L.syntax
  else if (s.scalar []).isSome then textpc%L.skipNameSpace_40 else textpc%L.selectName

theorem scalarTest (s : Symbol) :
    (s.scalar []).isSome = true ↔ s.name.length = 1 ∧ s.kind.isSome = true := by
  rw [←String.length_toList]
  unfold Symbol.scalar
  cases s.name.toList with
  | nil => simp
  | cons c cs =>
    cases cs <;> cases s.kind <;> simp [guard]

theorem scalarGate (mode : s.get .X3 = flag dim)
    (width : s.get .X15 = tag sym.kind) (len : s.get .X20 = .ofNat 64 sym.name.length)
    (fit : sym.name.length ≤ 40) :
    ∃ t, Frame s t [] ∧ Path 5 textpc%L.skipNameSpace_20 s (scalarPC sym dim) t := by
  have base := Path.step (textstep%L.skipNameSpace_20 s)
  unfold scalarPC
  cases dim
  case true =>
    rw [ite_eq_left (by rw [mode];decide)] at base
    exact ⟨_,.refl,base.extend (by decide)⟩
  rw [ite_eq_right (by rw [mode];decide)] at base
  have p := extendStep (extendStep base (textstep%L.skipNameSpace_24 _)) (textstep%L.skipNameSpace_28 _)
  have short : s.get .X20 = 1 ↔ sym.name.length = 1 := by
    rw [len,←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  simp only [Bool.false_eq_true,ite_false,scalarTest]
  by_cases small : sym.name.length = 1
  case neg =>
    rw [ite_eq_right (by simp [small])]
    rw [ite_eq_left (by simp only [compared_eq,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,
      short,small,not_false_eq_true])] at p
    exact ⟨_,Frame.refl.cmp,p.extend (by decide)⟩
  rw [ite_eq_right (by simp only [compared_eq,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,
    short,small,not_true_eq_false,not_false_eq_true])] at p
  have q := extendStep (extendStep p (textstep%L.skipNameSpace_32 _)) (textstep%L.skipNameSpace_36 _)
  simp only [compared_eq,get_compared,width,small,true_and] at q ⊢
  generalize sym.kind = k at q ⊢
  cases k with
  | none => exact ⟨_,Frame.refl.cmp.cmp,q⟩
  | some ty => cases ty <;> exact ⟨_,Frame.refl.cmp.cmp,q⟩

end GWBasic.Proofs.Text.Expression.Symbols
