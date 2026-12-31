import GWBasic.Proofs.Text.Expression.LiteralSource
import GWBasic.Proofs.Text.Expression.Top
import GWBasic.Proofs.Text.Expression.Indexed

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Flow (head size)
open Statement (Fragment Cursor)

variable {pc dst : Int64} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {last : Nat} {a n : Nat} {c : Char}

namespace Literal

open Temps (At Kept ptr start)
open High (HasByte writeByte)
open Control.Reference (keep)

variable {e : MachineData} {p q : Word} {b : UInt8} {cs : List Char} {bs : List UInt8}

/-! Move the cursor over a literal one byte at a time. The load uses
the full base and index. The cursor bounds justify the low memory read. -/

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

/-! The prefix already copied into a temporary slot. A write to the
next index appends one byte and leaves the prefix intact. -/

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
