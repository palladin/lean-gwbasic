import GWBasic.Proofs.Text.Expression.Symbols.Heap.Record

/-! Decode a little-endian halfword from two bytes of the workspace. -/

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


theorem decode (fit : i < 65536) :
    ((BitVec.ofBytes 16 (littleEndian i 2)).zeroExtend 32).zeroExtend 64 = BitVec.ofNat 64 i := by
  have eq : Int.ofBytes (littleEndian i 2) = i := by
    change Int.ofBytes [i.toUInt8,(i >>> 8).toUInt8] = _
    rw [Int.ofBytes_cons,Int.ofBytes_cons,Nat.shiftRight_eq_div_pow]
    change (0 * 256 + ((i / 2^8 % 256 : Nat) : Int)) * 256 + ((i % 256 : Nat) : Int) = _
    omega
  rw [BitVec.ofBytes,eq,BitVec.ofInt_natCast]
  rw [←BitVec.toNat_inj]
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem single (data : CPU.DataRep s d) (lt : i < 65536) (value : s.read (.ofNat 64 i) = b) :
    Mem.loadBytes d.dmem (.ofNat 64 i) 1 = some [b] := by
  have mapped := data.mem (.ofNat 64 i) (by rw [BitVec.toNat_ofNat];omega)
  rw [CPU.State.read,small_mask lt] at value
  rw [value] at mapped
  exact mapped

theorem join {a b : UInt8} (h : Mem.loadBytes d.dmem x 1 = some [a])
    (k : Mem.loadBytes d.dmem (x+1) 1 = some [b]) :
    Mem.loadBytes d.dmem x 2 = some [a,b] := by
  simp [Mem.loadBytes,show List.range 1 = [0] from rfl,show List.range 2 = [0,1] from rfl,
    List.mapM_cons,List.mapM_nil] at h k ⊢
  simp [k]
  cases eq : d.dmem[x]? <;> simp [eq] at h ⊢
  exact h

theorem pair (data : CPU.DataRep s d) (fit : p+2 ≤ 65536) (buf : bytesAt s p (littleEndian i 2)) :
    Mem.loadBytes d.dmem (.ofNat 64 p) 2 = some (littleEndian i 2) := by
  have lo := single data (i:=p) (by omega) (buf 0 (by simp [littleEndian]))
  have hi := single data (i:=p+1) (by omega) (buf 1 (by simp [littleEndian]))
  rw [BitVec.ofNat_add] at hi
  exact join lo hi

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
