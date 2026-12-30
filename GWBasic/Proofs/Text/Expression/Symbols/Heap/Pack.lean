import GWBasic.Proofs.Text.Expression.Symbols.Heap.Capacity

/-! A low halfword store updates two consecutive workspace bytes and leaves all high memory unchanged. -/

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


theorem encode (fit : i < 65536) :
    (((BitVec.ofNat 64 i).take 32).take 16).toBytes 2 = littleEndian i 2 := by
  have eq : Int.ofBytes (littleEndian i 2) = i := by
    change Int.ofBytes [i.toUInt8,(i >>> 8).toUInt8] = _
    rw [Int.ofBytes_cons,Int.ofBytes_cons,Nat.shiftRight_eq_div_pow]
    change (0 * 256 + ((i / 2^8 % 256 : Nat) : Int)) * 256 + ((i % 256 : Nat) : Int) = _
    omega
  have trunc : ((BitVec.ofNat 64 i).take 32).take 16 = BitVec.ofInt 16 (Int.ofBytes (littleEndian i 2)) := by
    rw [eq,BitVec.ofInt_natCast,←BitVec.toNat_inj]
    simp [BitVec.take]
  rw [trunc,BitVec.toBytes,BitVec.toInt_ofInt]
  exact Int.toBytes_bmod_ofBytes 2 _ (by simp [littleEndian])

def store (d : MachineData) (p : Nat) (bs : List UInt8) :=
  {d with dmem := Mem.storeBytes d.dmem (.ofNat 64 p) bs}

theorem upper (d : MachineData) (fit : p+bs.length ≤ 65536) : CPU.PreservesUpper d (store d p bs) := by
  refine ⟨rfl,rfl,fun x n lo hi => ?_⟩
  apply loadBytes_disjoint
  all_goals first | omega | simp only [BitVec.toNat_ofNat];omega

theorem data (h : CPU.DataRep s d) (written : Writes s t p bs []) (fit : p+bs.length ≤ 65536)
    (flags : s.equal = t.equal ∧ s.ge = t.ge ∧ s.signedLT = t.signedLT) : CPU.DataRep t (store d p bs) := by
  refine ⟨fun r => (h.vars r).trans (written.reg _ (by simp)).symm,?_,h.equal.trans flags.1,
    h.ge.trans flags.2.1,h.signedLT.trans flags.2.2⟩
  intro x lt
  let i := x.toNat
  have eq : x = .ofNat 64 i := by simp [i]
  have small : i < 65536 := lt
  rw [eq,←small_mask small]
  have goal : Mem.loadBytes (store d p bs).dmem (.ofNat 64 i) 1 = some [t.read (.ofNat 64 i)] := by
    by_cases apart : i < p ∨ p+bs.length ≤ i
    · have buf : bytesAt s i [s.read (.ofNat 64 i)] := bytesAt.cons.mpr ⟨rfl,bytesAt.nil⟩
      have read := (bytesAt.cons.mp (written.preserve fit buf (by simp;omega) (by simp;omega))).1
      rw [read,store]
      dsimp only
      rw [loadBytes_disjoint _ _ _ _ _ (by rw [BitVec.toNat_ofNat];omega)
        (by rw [BitVec.toNat_ofNat];omega) (by simp only [BitVec.toNat_ofNat];omega)]
      exact single h small rfl
    obtain ⟨j,atIndex⟩ : ∃ j, i = p+j := ⟨i-p,by omega⟩
    rw [atIndex]
    have read := written.bytes fit j (by omega)
    rw [read,BitVec.ofNat_add]
    have get := loadBytes_written d.dmem bs (.ofNat 64 p) j 1 (by omega) (by omega)
    rw [List.drop_eq_getElem_cons (by omega : j < bs.length)] at get
    exact get
  rw [small_mask small]
  rw [CPU.State.read,small_mask small] at goal
  exact goal

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
