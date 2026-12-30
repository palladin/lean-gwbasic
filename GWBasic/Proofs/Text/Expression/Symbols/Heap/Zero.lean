import GWBasic.Proofs.Text.Expression.Symbols.Heap.Byte

/-! The descending zero-fill starts at the last byte, stops exactly at offset 56, and never overwrites the header. -/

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

open Interactive.Entry (Writes get_write byte_widen)


verify_text L.zeroCell .. L.zeroCell
verify_text L.zeroCell_8 .. L.zeroCell_12

theorem clearOne (h : At n textpc%L.zeroCell s m)
    (base : s.get .X27 = .ofNat 64 p) (len : s.get .X16 = .ofNat 64 (56+j+1))
    (fit : p+56+j < 65536) (gas : Nat) :
    ∃ t u, Writes s t (p+56+j) [0] [.X16] ∧ At n (if j=0 then resolved else textpc%L.zeroCell) t u ∧
      CPU.PreservesUpper m.data u.data ∧ t.get .X16 = .ofNat 64 (56+j) ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,ha,ka,ea⟩ := h.step (textstep%L.zeroCell _) (gas+3)
  let v := s.put .X16 (s.get .X16 - 1)
  have f : Frame s v [.X16] := Frame.refl.put (by decide)
  have off : v.get .X16 = .ofNat 64 (56+j) := by
    unfold v
    rw [get_put,ite_eq_left rfl,len,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have addr : v.get .X27 + v.get .X16 = .ofNat 64 (p+56+j) := by
    rw [f.reg _ (by decide),base,off,Nat.add_assoc p 56,BitVec.ofNat_add p]
  obtain ⟨b,hb,kb,eb⟩ := clear ha addr fit (gas+2)
  obtain ⟨c,hc,kc,ec⟩ := hb.step (textstep%L.zeroCell_8 _) (gas+1)
  obtain ⟨u,last',ku,eu⟩ := hc.step (textstep%L.zeroCell_12 _) gas
  let z := v.write (.ofNat 64 (p+56+j)) 0
  let t := compared z .X16 56
  have cmp : t.equal = true ↔ j=0 := by
    unfold t z
    rw [compared_eq,beq_iff_eq,get_write,off,←BitVec.toNat_inj,BitVec.toNat_ofNat]
    change _ = 56 ↔ _
    omega
  have written : Writes s t (p+56+j) [0] [.X16] := ((Writes.byte 0).before f).after Frame.refl.cmp
  refine ⟨t,u,written,?_,ka.trans (kb.trans (kc.trans ku)),off,ea.trans (eb.trans (ec.trans eu))⟩
  by_cases eq : j=0
  · rw [ite_eq_left eq]
    rw [ite_eq_right (by simp;exact cmp.mpr eq)] at last'
    exact last'
  rw [ite_eq_right eq]
  rw [ite_eq_left (by simp;exact Bool.eq_false_iff.mpr (mt cmp.mp eq))] at last'
  exact last'

theorem zeros (h : At n textpc%L.zeroCell s m)
    (base : s.get .X27 = .ofNat 64 p) (len : s.get .X16 = .ofNat 64 (56+j))
    (pos : 0 < j) (fit : p+56+j ≤ 65536) (gas : Nat) :
    ∃ t u, Writes s t (p+56) (List.replicate j 0) [.X16] ∧ At n resolved t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4*j) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  induction j generalizing s m with
  | zero => omega
  | succ j ih =>
    rw [show gas+4*(j+1) = gas+4*j+4 by omega]
    obtain ⟨z,b,wz,hz,kz,count,ez⟩ := clearOne (j:=j) h base len (by omega) (gas+4*j)
    rw [ez]
    by_cases test : j=0
    · subst j
      rw [ite_eq_left rfl] at hz
      exact ⟨z,b,wz,hz,kz,rfl⟩
    rw [ite_eq_right test] at hz
    obtain ⟨t,u,wt,hu,ku,eu⟩ := ih hz ((wz.reg _ (by decide)).trans base) count (by omega) (by omega)
    rw [show List.replicate (j+1) (0:UInt8) = List.replicate j 0 ++ [0] by
      have eq := congrArg List.reverse (List.replicate_succ (n:=j) (a:=(0:UInt8)))
      simpa only [List.reverse_replicate,List.reverse_cons] using eq]
    refine ⟨t,u,Writes.snoc ?_ wt (by rw [List.length_replicate];omega),hu,kz.trans ku,eu⟩
    rw [List.length_replicate];exact wz

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
