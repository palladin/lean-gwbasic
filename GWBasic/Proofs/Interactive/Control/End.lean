import GWBasic.Proofs.Interactive.Control.Begin

/-! EOL and comments follow the same path. For a stored statement the
skip loop advances over the unexecuted suffix, including packed data. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line)
open Store (start records)

verify_pc L.endLine .. L.endLine_4
verify_pc L.skipOther_8

variable {s : Spec.State} {loc : Option Nat} {m : CPU.State} {gas stop : Nat}
  {xs : Code} {ls : List Line}

theorem endLine (h : Active s loc m) (place : Place s.work m stop loc ls)
    (buf : Buffer stop xs m) (ptr : m.get .X4 = .ofNat 64 (address stop xs))
    (enough : 40000 ≤ gas) :
    Sim (Spec.beginLine .terminal s ls) (exec gas pc%L.endLine m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 2
  let a := compared m .X24 0
  have active := h.cmp .X24 0
  rw [more (step%L.endLine _), more (step%L.endLine_4 _), compared_eq, h.direct]
  cases place with
  | direct _ =>
    rw [ite_eq_left (by decide)]
    exact prompt active (by omega)
  | @stored pre l post split _ endPtr =>
    rw [ite_eq_right (by change ¬((1 : Word) == 0) = true; decide)]
    have hi := buf.hi
    have sz := buf.bound
    have last := buf.endAt
    obtain ⟨g, t, lo, skip, fr, pos⟩ := Store.skipTail.run (s := a) buf.ok k 13788
      (by change 13788 + 11 + 11 * size xs ≤ _; omega)
      (by change address stop xs + size xs < _; omega) ptr buf.bytes
    obtain ⟨u, rfl⟩ := splitGas g 1
    have move : exec (u+1) pc%L.skipOther_8 t = exec u pc%L.beginLine (t.put .X10 (t.get .X4)) := more (step%L.skipOther_8 t)
    have newSplit : s.work.lines = (pre ++ [l]) ++ ls := by simp [split]
    have addr : start (pre ++ [l]) = stop+1 := by
      rw [← endPtr]
      simp only [start, records, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, Nat.add_assoc]
    have idx : (t.put .X10 (t.get .X4)).get .X10 = .ofNat 64 (start (pre ++ [l])) := by
      rw [get_put, ite_eq_left rfl, addr, pos]
      change BitVec.ofNat 64 (address stop xs + size xs + 1) = _
      rw [last]
    have keep : Frame a (t.put .X10 (t.get .X4)) [.X4, .X1, .X27, .X10] :=
      (fr.weaken (by decide)).put (by decide)
    rw [skip]
    change Sim _ (exec (u+1) pc%L.skipOther_8 t)
    rw [move]
    exact beginLine (active.keep keep) newSplit idx (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow
