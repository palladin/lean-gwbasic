import GWBasic.Proofs.Text.Statement.Cursor

/-! Advancing the token pointer by one byte and fetching the new
tag. This is safe even when the new tag is the terminator. -/

namespace GWBasic.Proofs.Text.Statement

open AArch64 Interactive
open Interactive.Entry

def fetchNext (s : CPU.State) :=
  let v := s.get .X4 + 1
  let addr := mask v
  ((s.put .X4 v).put .X27 addr).put .X1 (CPU.widen (s.read addr))

def Reads (region : Block.Region) (pc dst : Int64) : Prop :=
  ∀ gas s, Block.exec region (gas+3) pc s = Block.exec region gas dst (fetchNext s)

macro "read_steps " step:ident a:term:max b:term:max c:term:max : tactic => `(tactic| (
  intro gas s
  rw [$step:ident ($a _), $step:ident ($b _), get_put, ite_eq_left rfl,
    $step:ident ($c _), get_put, ite_eq_left rfl, read_put, read_put]
  rfl))

theorem fetch_frame (s : CPU.State) : Frame s (fetchNext s) Changes :=
  ((Frame.refl.put (by decide)).put (by decide)).put (by decide)

theorem Cursor.next {s : CPU.State} {stop b bs} (cur : Cursor stop (b::bs) s) :
    Cursor stop bs (fetchNext s) := by
  have n := cur.size
  rw [List.length_cons] at n
  have addr : stop - (b::bs).length + 1 = stop - bs.length := by rw [List.length_cons]; omega
  have pos : s.get .X4 + 1 = .ofNat 64 (stop - bs.length) := by
    rw [cur.ptr,←addr,BitVec.ofNat_add]; rfl
  have mem := (bytesAt.cons.mp cur.data).2
  rw [addr] at mem
  have head : s.read (.ofNat 64 (stop - bs.length)) = bs.headD 0 := by
    cases bs <;> exact (bytesAt.cons.mp mem).1
  refine ⟨cur.fits,by omega,mem.same rfl,?_,?_⟩
  · simp [fetchNext,get_put]; exact pos
  · rw [fetchNext]; dsimp only
    rw [get_put,ite_eq_left rfl,pos,small_mask (show stop - bs.length < 65536 by have := cur.fits; omega),head]

end GWBasic.Proofs.Text.Statement
