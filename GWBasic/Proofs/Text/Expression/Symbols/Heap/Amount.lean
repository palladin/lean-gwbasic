import GWBasic.Proofs.Text.Expression.Symbols.Heap.Fresh

/-! Load the declared bounds and compute the exact allocation size, including string arrays. -/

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

open Spec.Action (resolve allocate)
variable {done : Action.Done (Binding × Nat)}


verify_text L.makeSymbol .. L.makeSymbol_4
verify_text L.sizeSymbol_4 .. L.cellSize_4

abbrev amountPC : Int64 := textpc%L.cellSize_8
abbrev allocating : List XReg := [.X0,.X16,.X19,.X20,.X21,.X22]

structure Amount (sym : Symbol) (ix : List Nat) (s : CPU.State) : Prop where
  bytes : s.get .X16 = .ofNat 64 (fresh sym ix).size
  width : s.get .X20 = .ofNat 64 (sub ix 0 + 1)
  height : s.get .X21 = .ofNat 64 (sub ix 1 + 1)

theorem widthPath (s : CPU.State) (ty : s.get .X15 = tag sym.kind) :
    ∃ t, Frame s t [.X22] ∧ t.get .X22 = .ofNat 64 sym.size ∧
      Path 4 textpc%L.sizeSymbol_16 s textpc%L.cellSize t := by
  let z := s.put .X22 (s.get .X15)
  have f : Frame s z [.X22] := Frame.refl.put (by decide)
  have test : (compared z .X15 1).equal = true ↔ sym.kind = none := by
    rw [compared_eq,f.reg _ (by decide),ty,beq_iff_eq,string_width]
  have p := steps% L.sizeSymbol_16 .. L.sizeSymbol_24 from s
  cases kind : sym.kind with
  | none =>
    rw [ite_eq_right (by simp;exact test.mpr kind)] at p
    have q := extendStep p (textstep%L.sizeSymbol_28 _)
    refine ⟨_,by keep_registers,?_,q⟩
    rw [get_put,ite_eq_left rfl,Symbol.size,kind];rfl
  | some k =>
    have no := Bool.eq_false_iff.mpr (mt test.mp (by simp [kind]))
    rw [ite_eq_left (by simp;exact no)] at p
    refine ⟨_,by keep_registers,?_,p.extend (by decide)⟩
    rw [get_compared,get_put,ite_eq_left rfl,ty,kind,Symbol.size,kind];cases k <;> rfl

theorem amountPath (w : s.get .X20 = .ofNat 64 (sub ix 0)) (v : s.get .X21 = .ofNat 64 (sub ix 1))
    (ty : s.get .X15 = tag sym.kind) (lim : Indices ix) :
    ∃ t, Frame s t allocating ∧ Amount sym ix t ∧ Path 9 textpc%L.sizeSymbol_4 s amountPC t := by
  let a := (s.put .X20 (s.get .X20 + 1)).put .X21 ((s.put .X20 (s.get .X20 + 1)).get .X21 + 1)
  let b := a.put .X16 (a.get .X20 * a.get .X21)
  have f : Frame s b allocating := by unfold b a;keep_registers
  have p : Path 3 textpc%L.sizeSymbol_4 s textpc%L.sizeSymbol_16 b :=
    steps% L.sizeSymbol_4 .. L.sizeSymbol_12 from s
  obtain ⟨z,fz,bytes,loop⟩ := widthPath b ((f.reg _ (by decide)).trans ty)
  have q := steps% L.cellSize .. L.cellSize_4 from z
  have first : z.get .X20 = .ofNat 64 (sub ix 0+1) := by
    rw [fz.reg _ (by decide)];simp [b,a,get_put,w,BitVec.ofNat_add]
  have second : z.get .X21 = .ofNat 64 (sub ix 1+1) := by
    rw [fz.reg _ (by decide)];simp [b,a,get_put,v,BitVec.ofNat_add]
  have count : z.get .X16 = z.get .X20 * z.get .X21 := by
    rw [fz.reg _ (by decide),fz.reg _ (by decide),fz.reg _ (by decide)]
    simp [b,get_put]
  refine ⟨_,?_,?_,p.add (loop.add q)⟩
  · exact (f.trans (fz.weaken (by decide))).put (by decide) |>.put (by decide)
  constructor
  · simp [get_put,count,first,second,bytes,size lim,BitVec.ofNat_add,BitVec.ofNat_mul]
    rw [BitVec.mul_comm,BitVec.add_comm]
  · simp [get_put,first]
  · simp [get_put,second]

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
