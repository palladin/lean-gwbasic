import GWBasic.Proofs.Text.Expression.LiteralBytes

/-! The copy loop accepts a non-quote printable character, checks
the length byte and advances by ten instructions. -/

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


abbrev copyRegs : List XReg := [.X4,.X1,.X19]
abbrev charBytes (cs : List Char) := cs.map (·.toNat.toUInt8)

theorem one (h : At (n+1) textpc%L.literalCharacter s m) (small : n < 256)
    (slot : Slot n s) (cur : Cursor last (b::c.toNat.toUInt8::bs) s)
    (print : Printable c) (inside : c ≠ '"') (copied : Copied m.data n cs)
    (len : cs.length+1 < 256) (count : s.get .X19 = .ofNat 64 cs.length) (gas : Nat) :
    ∃ t u, Frame s t copyRegs ∧ At (n+1) textpc%L.literalCharacter t u ∧
      Kept n m.data u.data ∧ Cursor last (c.toNat.toUInt8::bs) t ∧
      Copied u.data n (cs++[c]) ∧ t.get .X19 = .ofNat 64 (cs.length+1) ∧
      Console.cycle .terminal (gas+10) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,v,fr,h1,here,k1,x1⟩ := read h cur (gas+7)
  have size := Interactive.Entry.Store.printable_byte print
  have nz : (c.toNat.toUInt8::bs).headD 0 ≠ 0 := by
    change c.toNat.toUInt8 ≠ 0
    intro eq
    rw [eq] at size
    have := print.1
    change 0 = c.toNat at size;omega
  rw [ite_eq_right nz] at h1
  let d := compared a .X1 34
  let e := d.put .X19 (d.get .X19 + 1)
  let t := compared e .X19 256
  have ch : a.get .X1 = CPU.widen c.toNat.toUInt8 := here.head
  have plain : d.equal ≠ true := by
    intro eq
    rw [show d.equal = (a.get .X1 == 34) from rfl,ch,beq_iff_eq] at eq
    have byte := (by decide +kernel : ∀ b : UInt8, CPU.widen b = 34 → b = 34) _ eq
    rw [byte] at size
    exact inside (Char.ext (UInt32.toNat_inj.mp size.symm))
  have updated : e.get .X19 = .ofNat 64 (cs.length+1) := by
    unfold e
    rw [get_put,ite_eq_left rfl,show d.get .X19 = a.get .X19 from rfl,
      fr.reg _ (by decide),count,BitVec.ofNat_add];rfl
  have good : t.ge ≠ true := by
    unfold t
    intro ge
    rw [compared_ge,updated,decide_eq_true_eq,BitVec.le_def,BitVec.toNat_ofNat] at ge
    change 256 ≤ _ at ge;omega
  have keep : Frame a t [.X19] := by unfold t e d;keep_registers
  obtain ⟨w,h2,k2,x2⟩ := h1.path (cost := 5) (by
    rw [more (textstep%L.literalCharacter_12 a),more (textstep%L.literalCharacter_16 d),ite_eq_right plain,
      more (textstep%L.literalCharacter_20 d),more (textstep%L.literalCharacter_24 e),
      more (textstep%L.literalCharacter_28 t),ite_eq_right good]) (dst := textpc%L.literalCharacter_32)
      (t := t) (gas+2)
  have all : Frame s t copyRegs := (fr.weaken (by decide)).trans (keep.weaken (by decide))
  have cpy := copied.keep small (by omega) (k1.trans k2)
  obtain ⟨z,h3,k3,bytes,x3⟩ := write h2 small (slot.keep all) ((keep.reg _ (by decide)).trans ch) cpy
    len updated (gas+1)
  obtain ⟨u,h4,k4,x4⟩ := h3.step (textstep%L.literalCharacter_36 t) gas
  exact ⟨t,u,all,h4,((Kept.upper (k1.trans k2)).trans k3).trans (.upper k4),
    Control.Reference.keep here keep,bytes.keep small (by simpa using len) k4,updated,
    ((x1.trans x2).trans x3).trans x4⟩

end Literal


end GWBasic.Proofs.Text.Expression
