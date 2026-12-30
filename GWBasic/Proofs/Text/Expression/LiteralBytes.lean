import GWBasic.Proofs.Text.Expression.LiteralSteps

/-! The prefix already copied into a temporary slot. A write to the
next index appends one byte and leaves the prefix intact. -/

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


def Copied (d : MachineData) (n : Nat) (cs : List Char) :=
  ∀ j (h : j < cs.length),
    HasByte d (ptr n + .ofNat 64 (j+1)) cs[j].toNat.toUInt8

theorem Copied.keep (h : Copied d n cs) (small : n < 256) (len : cs.length < 256)
    (fr : CPU.PreservesUpper d e) : Copied e n cs := by
  intro j hj
  have pos := Temps.plus small (j := j+1) (by omega)
  unfold HasByte
  rw [fr.memory _ _ (by rw [pos,start];omega) (by rw [pos,start];omega)]
  exact h j hj

theorem Copied.finish (h : Copied d n cs) (small : n < 256) (len : cs.length < 256)
    (same : ∀ q : Word, q ≠ ptr n + .ofNat 64 0 →
      Mem.loadBytes e.dmem q 1 = Mem.loadBytes d.dmem q 1) :
    Copied e n cs := by
  intro j hj
  have ne : ptr n + BitVec.ofNat 64 (j+1) ≠ ptr n + BitVec.ofNat 64 0 := by
    intro eq
    have := congrArg BitVec.toNat eq
    rw [Temps.plus small (by omega),Temps.plus small (by decide)] at this;omega
  unfold HasByte
  rw [same _ ne]
  exact h j hj

theorem Copied.push (h : Copied d n cs) (small : n < 256) (len : cs.length + 1 < 256) (c : Char) :
    Copied (writeByte d (ptr n + .ofNat 64 (cs.length+1)) c.toNat.toUInt8) n (cs++[c]) := by
  intro j hj
  simp only [List.length_append,List.length_cons,List.length_nil] at hj
  by_cases old : j < cs.length
  · have a := Temps.plus small len
    have b := Temps.plus small (j := j+1) (by omega)
    rw [List.getElem_append_left old]
    unfold HasByte
    rw [High.apart _ _ _ (by omega) (by omega)]
    exact h j old
  have eq : j = cs.length := by omega
  subst j
  rw [List.getElem_append_right (Nat.le_refl _)]
  simpa using High.getByte d (ptr n + .ofNat 64 (cs.length+1)) c.toNat.toUInt8

structure Slot (n : Nat) (s : CPU.State) : Prop where
  tag : s.get .X15 = 1
  idx : s.get .X17 = .ofNat 64 n
  base : s.get .X16 = ptr n

theorem Slot.keep {rs : List XReg} (h : Slot n s) (fr : Frame s t rs)
    (tag : XReg.X15 ∉ rs := by decide) (idx : XReg.X17 ∉ rs := by decide)
    (base : XReg.X16 ∉ rs := by decide) : Slot n t :=
  ⟨(fr.reg _ tag).trans h.tag,(fr.reg _ idx).trans h.idx,(fr.reg _ base).trans h.base⟩

theorem write (h : At (n+1) textpc%L.literalCharacter_32 s m) (small : n < 256)
    (slot : Slot n s) (ch : s.get .X1 = CPU.widen c.toNat.toUInt8)
    (copied : Copied m.data n cs) (len : cs.length+1 < 256)
    (count : s.get .X19 = .ofNat 64 (cs.length+1)) (gas : Nat) :
    ∃ u, At (n+1) textpc%L.literalCharacter_36 s u ∧ Kept n m.data u.data ∧
      Copied u.data n (cs ++ [c]) ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let addr := ptr n + BitVec.ofNat 64 (cs.length+1)
  have pos : addr.toNat = start n + (cs.length+1) := Temps.plus small len
  have hi : addr.toNat < 139264 := by rw [pos,start];omega
  have mapped := h.area.mapped addr (by rw [pos,start];omega) hi
  have p : s.get .X16 + s.get .X19 = addr := by rw [slot.base,count]
  have val : CPU.byte (s.get .X1) = c.toNat.toUInt8 := by
    rw [ch];exact (by decide +kernel : ∀ b : UInt8, CPU.byte (CPU.widen b) = b) _
  have act := Temps.storeIndexed (pc := textpc%L.literalCharacter_32) (h.rep.state.data.pc s.pc)
    .X1 .X16 .X19 p val mapped
  obtain ⟨after,kept,eq⟩ := h.save (by omega : start n ≤ addr.toNat) hi act gas
  exact ⟨_,after,kept,copied.push small len c,eq⟩

end Literal


end GWBasic.Proofs.Text.Expression
