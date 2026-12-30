import GWBasic.Proofs.Text.Expression.Symbols.Heap.Zero

/-! Copy each identifier byte into the new header without disturbing the current program or input line. -/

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


verify_text L.saveLetter_8 .. L.saveLetter_20

abbrev copyRegs : List XReg := [.X0,.X3]
abbrev copied : Int64 := textpc%L.saveLetter_20

theorem copyOne (h : At n textpc%L.saveLetter s m)
    (src : s.get .X5 = .ofNat 64 ptr) (dest : s.get .X14 = .ofNat 64 p)
    (pos : s.get .X3 = .ofNat 64 i) (len : s.get .X8 = .ofNat 64 (i+1+j))
    (small : i+1+j ≤ 40) (lhs : ptr+i < 65536) (rhs : p+i < 65536)
    (value : s.read (.ofNat 64 (ptr+i)) = b) (gas : Nat) :
    ∃ t u, Writes s t (p+i) [b] copyRegs ∧ At n (if j=0 then copied else textpc%L.saveLetter) t u ∧
      CPU.PreservesUpper m.data u.data ∧ t.get .X3 = .ofNat 64 (i+1) ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨l,hl,kl,el⟩ := lowLoad (base:=.X5) (off:=.X3) (reg:=.X0) h
    (by rw [src,pos,BitVec.ofNat_add]) lhs value (gas+4)
  obtain ⟨r,hr,kr,er⟩ := indexed hl (base:=.X14) (off:=.X3) (reg:=.X0) (b:=b)
    (by simp [get_put,dest,pos,BitVec.ofNat_add]) rhs (by simp [get_put,byte_widen]) (gas+3)
  obtain ⟨v,hv,kv,ev⟩ := hr.step (textstep%L.saveLetter_8 _) (gas+2)
  obtain ⟨z,hz,kz,ez⟩ := hv.step (textstep%L.saveLetter_12 _) (gas+1)
  obtain ⟨u,last',ku,eu⟩ := hz.step (textstep%L.saveLetter_16 _) gas
  let a := (s.put .X0 (CPU.widen b)).write (.ofNat 64 (p+i)) b
  let q := a.put .X3 (a.get .X3 + 1)
  let t := compared q .X3 (q.get .X8 <<< (0:Nat))
  have written : Writes s t (p+i) [b] copyRegs := ((Writes.byte b).before
    (Frame.refl.put (by decide))).after (Frame.refl.put (by decide)).cmp
  have inc : q.get .X3 = .ofNat 64 (i+1) := by simp [q,a,get_put,get_write,pos,BitVec.ofNat_add]
  have cmp : t.ge = true ↔ j=0 := by
    have read : q.get .X8 = .ofNat 64 (i+1+j) := (written.reg _ (by decide)).trans len
    unfold t
    rw [compared_ge,inc,read,BitVec.shiftLeft_zero,decide_eq_true_eq,
      BitVec.le_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  refine ⟨t,u,written,?_,kl.trans (kr.trans (kv.trans (kz.trans ku))),inc,el.trans (er.trans (ev.trans (ez.trans eu)))⟩
  change At n (if !t.ge then textpc%L.saveLetter else copied) t u at last'
  by_cases eq : j=0
  · rw [ite_eq_left eq]
    rw [ite_eq_right (by simp;exact cmp.mpr eq)] at last'
    exact last'
  rw [ite_eq_right eq]
  rw [ite_eq_left (by simp;exact Bool.eq_false_iff.mpr (mt cmp.mp eq))] at last'
  exact last'

theorem copy (h : At n textpc%L.saveLetter s m)
    (src : s.get .X5 = .ofNat 64 ptr) (dest : s.get .X14 = .ofNat 64 p)
    (pos : s.get .X3 = .ofNat 64 i) (len : s.get .X8 = .ofNat 64 (i+bs.length))
    (small : i+bs.length ≤ 40) (nonempty : 0 < bs.length)
    (lhs : ptr+i+bs.length ≤ 65536) (rhs : p+i+bs.length ≤ 65536)
    (away : ptr+i+bs.length ≤ p+i ∨ p+i+bs.length ≤ ptr+i)
    (buf : bytesAt s (ptr+i) bs) (gas : Nat) :
    ∃ t u, Writes s t (p+i) bs copyRegs ∧ At n copied t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+5*bs.length) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  induction bs generalizing i s m with
  | nil => simp at nonempty
  | cons b bs ih =>
    rw [List.length_cons] at small len lhs rhs away ⊢
    obtain ⟨read,rest⟩ := bytesAt.cons.mp buf
    rw [show gas+5*(bs.length+1) = gas+5*bs.length+5 by omega]
    obtain ⟨v,z,wz,hz,kz,inc,ez⟩ := copyOne (j:=bs.length) h src dest pos
      (by rw [len,show i+(bs.length+1)=i+1+bs.length by omega]) (by omega)
      (by omega) (by omega) read (gas+5*bs.length)
    rw [ez]
    by_cases empty : bs.length = 0
    · rw [ite_eq_left empty] at hz
      rw [List.eq_nil_of_length_eq_zero empty]
      exact ⟨v,z,wz,hz,kz,rfl⟩
    rw [ite_eq_right empty] at hz
    have tail := wz.preserve (by simp;omega) rest (by omega) (by simp;omega)
    rw [Nat.add_assoc] at tail
    obtain ⟨t,u,wt,hu,ku,eu⟩ := ih hz ((wz.reg _ (by decide)).trans src) ((wz.reg _ (by decide)).trans dest)
      inc (by rw [wz.reg _ (by decide),len,show i+(bs.length+1)=i+1+bs.length by omega])
      (by omega) (by omega) (by omega) (by omega) (by omega) tail
    rw [←Nat.add_assoc] at wt
    exact ⟨t,u,wz.join wt,hu,kz.trans ku,eu⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
