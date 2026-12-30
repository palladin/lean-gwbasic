import GWBasic.Proofs.Text.Expression.Symbols.Heap.Bounds
import GWBasic.Proofs.Text.Expression.Symbols.Heap.Payload

/-! Scale the checked column-major index by the numeric width or by the full 256-byte string cell. -/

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

variable {ctx : Context st dst ret}

variable {dims : List Nat} {ans : Option Nat}


abbrev writes : List XReg := [.X16,.X19]

theorem string_width : tag sym.kind = 1 ↔ sym.kind = none := by
  cases sym.kind with
  | none => decide
  | some k => cases k <;> decide

theorem mul (value : s.get .X16 = .ofNat 64 i) (addr : s.get .X19 = .ofNat 64 p)
    (ty : s.get .X15 = tag sym.kind) :
    ∃ t, Frame s t [.X19] ∧ t.get .X19 = .ofNat 64 (p+i*sym.size) ∧
      Path 4 textpc%L.compareLetter_84 s resolved t := by
  have cmp : (compared s .X15 1).equal = true ↔ sym.kind = none := by
    rw [compared_eq,ty,beq_iff_eq,string_width]
  have p := steps% L.compareLetter_84 .. L.compareLetter_88 from s
  cases kind : sym.kind with
  | none =>
    rw [ite_eq_left (cmp.mpr kind)] at p
    have q := extendStep (extendStep p (textstep%L.indexString _)) (textstep%L.indexString_4 _)
    refine ⟨_,Frame.refl.cmp.put (by decide),?_,q⟩
    simp only [get_put,ite_true,get_compared,value,addr,Symbol.size,kind,BitVec.ofNat_add]
    rw [←BitVec.toNat_inj,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    omega
  | some k =>
    rw [ite_eq_right (fun e => by have test := cmp.mp e;rw [kind] at test;contradiction)] at p
    have q := extendStep (extendStep p (textstep%L.compareLetter_92 _)) (textstep%L.compareLetter_96 _)
    have width : tag sym.kind = .ofNat 64 sym.size := by
      rw [kind,Symbol.size,kind];cases k <;> rfl
    refine ⟨_,Frame.refl.cmp.put (by decide),?_,q⟩
    rw [get_put,ite_eq_left rfl,get_compared,get_compared,get_compared,value,addr,ty,width,
      BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_comm]

theorem stride (axes : Axes ix row.dimensions s) (base : s.get .X19 = .ofNat 64 (start row older+56))
    (ty : s.get .X15 = tag row.name.kind) :
    ∃ t, Frame s t writes ∧ t.get .X19 = .ofNat 64 (position row older (linear ix row.dimensions)) ∧
      Path 5 positionPC s resolved t := by
  let z := s.put .X16 (s.get .X17 * s.get .X20 + s.get .X16)
  have f : Frame s z [.X16] := Frame.refl.put (by decide)
  have val : z.get .X16 = .ofNat 64 (linear ix row.dimensions) := by
    unfold z
    rw [get_put,ite_eq_left rfl,axes.second,axes.width,axes.first,linear,
      BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_comm]
  obtain ⟨t,ft,pos,path⟩ := mul val ((f.reg _ (by decide)).trans base) ((f.reg _ (by decide)).trans ty)
  exact ⟨t,(f.weaken (by decide)).trans (ft.weaken (by decide)),pos,
    (Path.step (textstep%L.compareLetter_80 _)).add path⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
