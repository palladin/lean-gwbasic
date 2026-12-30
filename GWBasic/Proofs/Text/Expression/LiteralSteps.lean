import GWBasic.Proofs.Text.Expression.LiteralSource
import GWBasic.Proofs.Text.Expression.Top
import GWBasic.Proofs.Text.Expression.Indexed

/-! Move the cursor over a literal one byte at a time. The load uses
the full base and index. The cursor bounds justify the low memory read. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}

namespace Literal

open Temps (At Count Kept ptr start)
open High (Mapped HasByte writeByte)
open ImageIndex (opcode)
open Interactive.Entry.Store (Text Printable)
open Interactive.Entry (read_put afterSpaces leading compared compared_eq compared_ge)
open Control.Reference (keep)
open Control.Path (nextRegs exec more)

variable {e f : MachineData} {i p q : Word} {b : UInt8}
  {cs : List Char} {closed : Bool} {bs : List UInt8}


verify_text L.literalString .. L.literalCharacter
verify_text L.literalCharacter_12 .. L.literalCharacter_28
verify_text L.literalCharacter_36 .. L.literalClose
verify_text L.literalEnd_4 .. L.literalEnd_8

abbrev advanceRegs : List XReg := [.X4,.X1]

theorem fetch (h : At n textpc%L.literalCharacter s m) (cur : Cursor last (b::bs) s)
    (gas : Nat) :
    ∃ t u, Frame s t advanceRegs ∧ At n textpc%L.literalCharacter_8 t u ∧
      Cursor last bs t ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let addr := BitVec.ofNat 64 (last - bs.length)
  have size := cur.size
  rw [List.length_cons] at size
  have fits := cur.fits
  have plus : last - (b::bs).length + 1 = last - bs.length := by rw [List.length_cons];omega
  have pos : s.get .X4 + 1 = addr := by rw [cur.ptr];unfold addr;rw [←plus,BitVec.ofNat_add];rfl
  have mem := (bytesAt.cons.mp cur.data).2
  rw [plus] at mem
  have ch : s.read addr = bs.headD 0 := by cases bs <;> exact (bytesAt.cons.mp mem).1
  have mask : AArch64.mask addr = addr := small_mask (by omega)
  rw [CPU.State.read,mask] at ch
  let a := s.put .X4 (s.get .X4 + 1)
  let t := a.put .X1 (CPU.widen (bs.headD 0))
  obtain ⟨v,h1,k1,x1⟩ := h.step (textstep%L.literalCharacter s) (gas+1)
  have data : CPU.DataRep a v.data := h1.rep.state.data.pc a.pc
  have read : HasByte v.data addr (bs.headD 0) := by
    rw [←ch]
    exact data.mem addr (by unfold addr;rw [BitVec.toNat_ofNat];omega)
  have addrEq : a.get .X25 + a.get .X4 = addr := by
    have zero : a.get .X25 = 0#64 := h1.rep.safe.base
    rw [zero,BitVec.zero_add];simp [a,get_put];exact pos
  obtain ⟨u,h2,k2,x2⟩ := h1.assign (dst := textpc%L.literalCharacter_8)
    (r := .X1) (v := CPU.widen (bs.headD 0)) (Temps.loadIndexed data .X1 .X25 .X4 addrEq read) gas
  have fr : Frame s t advanceRegs := by unfold t a;keep_registers
  exact ⟨t,u,fr,h2,⟨fits,by omega,mem.same fr.mem,by simp [t,a,get_put];exact pos,
    by simp [t,get_put]⟩,k1.trans k2,x1.trans x2⟩

theorem read (h : At n textpc%L.literalCharacter s m) (cur : Cursor last (b::bs) s)
    (gas : Nat) :
    ∃ t u, Frame s t advanceRegs ∧ At n
      (if bs.headD 0 = 0 then textpc%L.literalEnd else textpc%L.literalCharacter_12) t u ∧
      Cursor last bs t ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨t,v,fr,h1,here,k1,x1⟩ := fetch h cur (gas+1)
  obtain ⟨u,h2,k2,x2⟩ := h1.branch false .X1 "literalEnd" textpc%L.literalEnd gas
  have test : Control.ZeroBranch.take false (t.get .X1) = true ↔ bs.headD 0 = 0 := by
    rw [here.head]
    exact (by decide +kernel : ∀ b : UInt8, Control.ZeroBranch.take false (CPU.widen b) = true ↔ b = 0) _
  simp only [test] at h2
  exact ⟨t,u,fr,h2,here,k1.trans k2,x1.trans x2⟩

end Literal


end GWBasic.Proofs.Text.Expression
