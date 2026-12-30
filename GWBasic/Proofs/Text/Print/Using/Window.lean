import GWBasic.Proofs.Text.Print.Using.Mask

/-! The mask cursor points at an unread byte string and X3 is its one-past-the-end address. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}
open Expression.Calls (Space Slot)
open Spec.Text (Field)
variable {fmt : Field}

open ImageIndex (opcode codeSize)
variable {pat : Pattern} {off cols col : Nat} {str : String}

open Entry.Flow (head packed size)
open Entry.Store.Extended (CodeOK)
open Entry.Packed (Holds)
open Statement (Fragment Cursor)
open Expression (Stack args rest budget Input Success Top Consumed)
open Expression.Temps (Kept Count skipCost)
open Spec (Code Datum)
open Spec.Session (perform lift)
open Evaluation (Focus)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {stop : Nat} {xs ys raw tail : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}

variable {mask : String} {ls : List Char}


verify_text L.usingCommand_8 .. L.usingCommand_8
verify_text L.usingCommand_16 .. L.usingCommand_24
verify_text L.usingCommand_32 .. L.usingCommand_32
verify_text L.usingCommand_40 .. L.maskPrefix_4
verify_text L.maskPrefix_12 .. L.fieldStartMask
verify_text L.fieldStartMask_8 .. L.fieldHashes_8
verify_text L.fieldHashes_16 .. L.fractionalHashes_8
verify_text L.fractionalHashes_16 .. L.maskEnd
verify_text L.maskEnd_8 .. L.maskEnd_16
verify_text L.maskEnd_24 .. L.maskEnd_24

structure Window (s : CPU.State) (d : MachineData) (cs : List Char) : Prop where
  buf : Buffer d (s.get .X5) cs
  limit : s.get .X3 = s.get .X5 + .ofNat 64 cs.length
  short : cs.length < 256

theorem Window.keep (h : Window s m.data cs) (a : At n pc s m) (b : At n dst t u)
    (fr : Frame s t rs) (upper : CPU.PreservesUpper m.data u.data)
    (ptr : XReg.X5 ∉ rs := by decide) (last : XReg.X3 ∉ rs := by decide) : Window t u.data cs := by
  refine ⟨?_,by rw [fr.reg _ last,fr.reg _ ptr,h.limit],h.short⟩
  rw [fr.reg _ ptr]
  exact h.buf.keep (a.rep.state.data.pc s.pc) (b.rep.state.data.pc t.pc) fr.mem upper

theorem Window.advance (h : Window s m.data (c::cs)) (a : At n pc s m) (b : At n dst t u)
    (fr : Frame s t rs) (upper : CPU.PreservesUpper m.data u.data)
    (ptr : t.get .X5 = s.get .X5 + 1) (last : XReg.X3 ∉ rs := by decide) : Window t u.data cs := by
  have := h.short
  rw [List.length_cons] at this
  refine ⟨?_,?_,by omega⟩
  · rw [ptr]
    exact h.buf.tail.keep (a.rep.state.data.pc s.pc) (b.rep.state.data.pc t.pc) fr.mem upper
  rw [fr.reg _ last,ptr,h.limit,List.length_cons,BitVec.ofNat_add,BitVec.add_assoc,
    BitVec.add_comm (.ofNat 64 cs.length)]
  rfl

theorem Window.test (h : Window s d cs) :
    (compared s .X5 (s.get .X3)).equal = true ↔ cs = [] := by
  rw [compared_eq,beq_iff_eq,h.limit]
  constructor
  · intro eq
    have size := h.short
    rw [BitVec.add_comm] at eq
    have z := congrArg (fun w : Word => (w-s.get .X5).toNat) eq
    simp only [BitVec.sub_self,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at z
    change 0 = cs.length % 2^64 at z
    exact List.length_eq_zero_iff.mp (by omega)
  rintro rfl
  simp

theorem byteEq (small : c.toNat ≤ 255) :
    CPU.widen c.toNat.toUInt8 = CPU.widen b ↔ c = Char.ofNat b.toNat := by
  rw [Entry.Scan.byte_eq,←UInt8.toNat_inj]
  have eq : c.toNat.toUInt8.toNat = c.toNat := Nat.mod_eq_of_lt (by omega : c.toNat < 256)
  rw [eq]
  constructor
  · intro h;rw [←h,Char.ofNat_toNat]
  intro h;rw [h]
  exact (show ∀ x : UInt8, (Char.ofNat x.toNat).toNat = x.toNat by decide +kernel) b

end GWBasic.Proofs.Text.Print.Using
