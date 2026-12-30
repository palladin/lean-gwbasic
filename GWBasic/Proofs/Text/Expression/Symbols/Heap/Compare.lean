import GWBasic.Proofs.Text.Expression.Symbols.Heap.Pointer

/-! The 32-bit comparison of two zero-extended name bytes takes the equality branch precisely on equal bytes. -/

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


open Kraken.AArch64 (StatusFlags)

theorem compareByte {a b : UInt8} (h : At n textpc%L.compareLetter_8 s m)
    (left : s.get .X20 = CPU.widen a) (right : s.get .X21 = CPU.widen b) (gas : Nat) :
    ∃ t u, Frame s t [] ∧ At n textpc%L.compareLetter_12 t u ∧ CPU.PreservesUpper m.data u.data ∧
      (t.equal = true ↔ a = b) ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let x := (CPU.widen a).take 32
  let y := (CPU.widen b).take 32
  let flags := StatusFlags.subs (w:=32) (x-y) x y
  let d := {m.data with status := flags}
  let t := {s with equal := flags.z, ge := flags.c, signedLT := flags.n != flags.v}
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have action : Machine.cpu ImageIndex.code.labels ⟨m.data,textpc%L.compareLetter_8⟩
      (opcode textpc%L.compareLetter_8) = .ok ⟨d,textpc%L.compareLetter_12⟩ := by
    let l := (CPU.val m.data .X20).take 32
    let r := (CPU.val m.data .X21).take 32 <<< (0 : Nat)
    change @Except.ok String MachineState ⟨{m.data with status := StatusFlags.subs (w:=32) (l-r) l r},
      textpc%L.compareLetter_12⟩ = _
    simp [l,r,data.values,left,right,d,flags,x,y]
  have after : CPU.DataRep t d := ⟨data.vars,data.mem,rfl,rfl,rfl⟩
  have valid : CPU.Safe ImageIndex.code.code.size (located textpc%L.compareLetter_12 t) :=
    ⟨by rw [ImageIndex.size];change addressOK codeSize textpc%L.compareLetter_12 = true;decide +kernel,h.rep.safe.lr,h.rep.safe.link,h.rep.safe.base,h.rep.safe.scratch⟩
  have kept : CPU.PreservesUpper m.data d := ⟨rfl,rfl,fun _ _ _ _ => rfl⟩
  refine ⟨t,_,⟨rfl,fun _ _ => rfl⟩,⟨⟨⟨rfl,after.pc _⟩,valid⟩,h.area.upper kept⟩,kept,?_,
    Zero.internal gas h.rep action⟩
  change (x-y == 0#32) = true ↔ _
  rw [beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_sub,←UInt8.toNat_inj]
  have lt := a.toNat_lt
  have rt := b.toNat_lt
  simp [x,y,CPU.widen,BitVec.take]
  omega

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
