import GWBasic.Proofs.Text.Statement.Scratch
import GWBasic.Proofs.Text.Statement.Branches

/-! A byte cursor is measured backward from the terminating zero. It
can address both the staged direct line and stored program records. -/

namespace GWBasic.Proofs.Text.Statement

open Core AArch64 Interactive
open Interactive.Entry (located Frame leading afterSpaces leading_le SpaceLoop get_put)
open Kraken.AArch64 (MachineState XReg)

abbrev Changes : List XReg := [.X27,.X1,.X4]

structure Cursor (stop : Nat) (bs : List UInt8) (s : CPU.State) : Prop where
  fits : stop < 65536
  size : bs.length ≤ stop
  data : bytesAt s (stop-bs.length) (bs ++ [0])
  ptr : s.get .X4 = .ofNat 64 (stop-bs.length)
  head : s.get .X1 = CPU.widen (bs.headD 0)

variable {stop gas i : Nat} {s t : CPU.State} {bs : List UInt8} {b : UInt8}

theorem length (bs : List UInt8) : leading bs + (afterSpaces bs).length = bs.length := by
  rw [leading, afterSpaces, ← List.length_append, List.takeWhile_append_dropWhile]

theorem Cursor.skip (fits : stop < 65536) (bound : bs.length ≤ stop)
    (buf : bytesAt s (stop-bs.length) (bs ++ [0]))
    (ptr : s.get .X4 = .ofNat 64 (stop-bs.length + leading bs))
    (head : s.get .X1 = CPU.widen ((afterSpaces bs).headD 0)) :
    Cursor stop (afterSpaces bs) s := by
  have n := length bs
  have eq : stop - (afterSpaces bs).length = stop-bs.length + leading bs := by omega
  have separate : bytesAt s (stop-bs.length)
      (bs.takeWhile (· == 32) ++ (afterSpaces bs ++ [0])) := by
    rw [← List.append_assoc, afterSpaces, List.takeWhile_append_dropWhile]
    exact buf
  exact ⟨fits,by omega,eq.symm ▸ (bytesAt.append.mp separate).2,by rw [eq]; exact ptr,head⟩

theorem Cursor.initial {w n} (h : Interactive.Entry.Scan.Ready w n bs s) :
    Cursor (61440 + bs.length) (afterSpaces bs) s := by
  have le : bs.length ≤ 2295 := h.size
  exact Cursor.skip (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact h.buffer)
    (by rw [Nat.add_sub_cancel]; exact h.cursor) h.first

theorem Cursor.keep (h : Cursor stop bs s) (fr : Frame s t []) : Cursor stop bs t :=
  ⟨h.fits,h.size,h.data.same fr.mem,(fr.reg _ (by decide)).trans h.ptr,
    (fr.reg _ (by decide)).trans h.head⟩

structure Drop (region : Block.Region) (pc dst : Int64) : Prop where
  add : ∀ gas s, Block.exec region (gas+1) pc s =
    Block.exec region gas (pc+4) (s.put .X4 (s.get .X4+1))
  spaces : SpaceLoop (Block.exec region) (pc+4) dst

theorem Drop.run {r pc dst} (d : Drop r pc dst) (cur : Cursor stop (b::bs) s) (gas : Nat) :
    ∃ t, Frame s t Changes ∧ Cursor stop (afterSpaces bs) t ∧
      Block.exec r (gas+4+leading bs*6+1) pc s = Block.exec r gas dst t := by
  have len := cur.size
  rw [List.length_cons] at len
  have pos : stop - (b::bs).length + 1 = stop - bs.length := by rw [List.length_cons]; omega
  let a := s.put .X4 (s.get .X4+1)
  have ptr : a.get .X4 = .ofNat 64 (stop - bs.length) := by
    unfold a
    rw [get_put, ite_eq_left rfl, cur.ptr, ← pos, BitVec.ofNat_add]; rfl
  have tail : bytesAt a (stop-bs.length) (bs ++ [0]) := by
    rw [← pos]
    exact (bytesAt.cons.mp cur.data).2.same rfl
  obtain ⟨t,mem,regs,idx,first,path⟩ := d.spaces.run gas
    (by have := cur.fits; omega) tail ptr
  have fr : Frame s t Changes := (Frame.refl.put (by decide) : Frame s a Changes).trans ⟨mem,regs⟩
  exact ⟨t,fr,Cursor.skip cur.fits (by omega) (tail.same mem) idx first,(d.add _ _).trans path⟩

theorem Drop.reaches {r pc dst} {m : MachineState} (d : Drop r pc dst)
    (cur : Cursor stop (b::bs) s) (rep : Block.Represents (located pc s) m)
    (cut : r.cut dst = true) (gas : Nat) :
    ∃ t u, Frame s t Changes ∧ Cursor stop (afterSpaces bs) t ∧
      Block.Represents (located dst t) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4+leading bs*6+1) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  obtain ⟨t,fr,next,path⟩ := d.run cur gas
  rw [Block.exit cut] at path
  obtain ⟨u,actual,upper,_,eq⟩ := Block.reaches rep path
  exact ⟨t,u,fr,next,actual,upper,eq⟩

end GWBasic.Proofs.Text.Statement
