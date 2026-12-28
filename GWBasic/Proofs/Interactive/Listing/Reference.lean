import GWBasic.Proofs.Interactive.Listing.Range

/-! Three sites read a line reference. A dot selects the current line,
a digit starts a line number, and every other token is an error. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)

open Spec.Parser (lineRef)
open Reader (digit)

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

def begins (x : Spec.Token) (code : Code) := ∃ rest, code = x :: rest

theorem split_begins {b : UInt8} (ok : Store.CodeOK xs)
    (lo : 32 ≤ b.toNat) (hi : b.toNat ≤ 126)
    (colon : b ≠ 58) (quote : b ≠ 39) :
    head xs = b ↔ begins (.char (Char.ofNat b.toNat)) (splitArgs xs).1 := by
  rw [head_char ok lo hi]
  have ne : Char.ofNat b.toNat ≠ ':' ∧ Char.ofNat b.toNat ≠ '\'' := by
    have test : ∀ a : UInt8, a ≠ 58 → a ≠ 39 → Char.ofNat a.toNat ≠ ':' ∧
        Char.ofNat a.toNat ≠ '\'' := by decide +kernel
    exact test _ colon quote
  cases xs with
  | nil => simp [begins, splitArgs, Spec.Parser.splitStatement.split]
  | cons x xs =>
    rw [splitArgs, Spec.Parser.splitStatement.split]
    split
    · rename_i h; simp at h; subst x; simp [begins, ne.1.symm]
    split
    · rename_i h; simp at h; subst x; simp [begins, ne.2.symm]
    · simp [begins]

theorem not_dot {code : Code} (no : ¬begins (.char '.') code) :
    lineRef code = (Spec.lineNumber code).map fun (n, tail) => (.number n, spaces tail) := by
  rw [lineRef]
  exact fun tail h => no ⟨tail, h⟩

theorem dropChar {pc dst : Int64} {c : Char} {reserve : Nat}
    (drop : DropOne pc dst) (cur : Cursor stop (.char c :: xs) m)
    (enough : reserve + 13775 ≤ gas) :
    ∃ g t, reserve ≤ g ∧ exec gas pc m = exec g dst t ∧
      Frame m t scanRegs ∧ Cursor stop (spaces xs) t := by
  have le : size xs ≤ 2295 := Nat.le_trans (size_le (List.suffix_cons _ _)) cur.bound
  have used : leading (packed xs) ≤ size xs := leading_le _
  obtain ⟨u, rfl⟩ : ∃ u, gas = u+4+leading (packed xs)*6+1 :=
    ⟨gas-(5+leading (packed xs)*6), by omega⟩
  obtain ⟨t, run, fr, out⟩ := drop.run cur rfl u
  exact ⟨u, t, by omega, run, fr, out⟩

def refTests (dot bad : Int64) : List Test.Case := [⟨.eq, 46, dot⟩, ⟨.lt, 48, bad⟩, ⟨.ge, 58, bad⟩]

private theorem ref_select (dot bad read : Int64) (b : UInt8) :
    Test.select read (CPU.widen b) (refTests dot bad) =
    if b = 46 then dot else if digit b then read else bad := by
  have isDot : (CPU.widen b == 46) = true ↔ b = 46 := by
    rw [beq_iff_eq]; exact Scan.byte_eq (v := 46)
  have d : ∀ b : UInt8, digit b ↔ (48 ≤ CPU.widen b ∧ ¬58 ≤ CPU.widen b) := by decide +kernel
  simp only [Test.select, Test.Case.holds, refTests, isDot, d]
  simp [BitVec.le_def]
  split
  · rfl
  · split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

structure RefCode (pc bad dst : Int64) (dot read : Int64) : Prop where
  test : Test.Chain .X1 read pc (refTests dot bad)
  current : ∀ g s, exec (g+1) dot s = exec g (dot+4) (s.put .X17 (s.get .X9))
  skip : DropOne (dot+4) dst
  digits : ∀ g s, exec (g+1) read s = exec g 8 (s.put .X30 (read+4).toUInt64.toBitVec)
  finish : ∀ g s, exec (g+1) (read+4) s = exec g dst s

theorem RefCode.run {pc bad dst dot read : Int64} {reserve : Nat}
    (code : RefCode pc bad dst dot read) (h : Status s p stop m)
    (cur : Cursor stop xs m) (enough : reserve + 29847 ≤ gas) :
    ∃ g t, reserve ≤ g ∧ Status s p stop t ∧
      (∀ q ∈ [XReg.X7, .X8], t.get q = m.get q) ∧
      ((lineRef (splitArgs xs).1 = none ∧ exec gas pc m = exec g bad t) ∨
      ∃ ref y, lineRef (splitArgs xs).1 = some (ref, (splitArgs y).1) ∧
        s.work.resolve ref ≤ 65529 ∧ t.get .X17 = .ofNat 64 (s.work.resolve ref) ∧
        Cursor stop y t ∧ exec gas pc m = exec g dst t) := by
  obtain ⟨k, rfl⟩ := splitGas gas 6
  obtain ⟨u, a, lo, branch, fr, next⟩ := cur.tests code.test k
  rw [ref_select] at branch
  have run : exec (k+6) pc m = _ := branch
  have h' := h.keep fr
  by_cases point : head xs = 46
  · obtain ⟨ys, eq⟩ : begins (.char '.') xs := (head_char cur.ok (by decide) (by decide)).mp point
    subst xs
    obtain ⟨v, rfl⟩ := splitGas u 1
    let b := a.put .X17 (a.get .X9)
    have init : Frame a b [.X17] := Frame.refl.put (by decide)
    obtain ⟨g, t, left, step, keep, after⟩ :=
      dropChar code.skip (next.keep init) (by omega : reserve + 13775 ≤ v)
    refine ⟨g, t, left, (h'.keep init).keep keep, ?_, .inr ⟨.current, spaces ys, ?_,
      h.active.valid.current, ?_, after, ?_⟩⟩
    · intro q hq
      have ne : q ∉ scanRegs ∧ q ∉ [XReg.X17] := by
        revert q; decide
      rw [keep.reg _ ne.1, init.reg _ ne.2, fr.reg _ (by simp)]
    · rw [split_cons _ (by decide) (by decide) (by decide), split_spaces]; rfl
    · rw [keep.reg _ (by decide)]
      simp [b, get_put, h'.active.stored.current, Workspace.resolve]
    · rw [run, ite_eq_left point, code.current, step]
  have no : ¬begins (.char '.') (splitArgs xs).1 :=
    mt (split_begins (b := 46) cur.ok (by decide) (by decide) (by decide) (by decide)).mpr point
  rw [ite_eq_right point] at run
  by_cases d : digit (head xs)
  · obtain ⟨v, rfl⟩ := splitGas u 1
    obtain ⟨g, t, y, n, left, call, act, after, small, val, ⟨ys, num, tail⟩, _, saved⟩ :=
      readCall h' next d (read+4) (by omega : (reserve+1) + 29839 ≤ v)
    obtain ⟨j, rfl⟩ := splitGas g 1
    refine ⟨j, t, by omega, act, fun q hq => (saved q hq).trans (fr.reg q (by simp)),
      .inr ⟨.number n, y, ?_, small, val, after, ?_⟩⟩
    · rw [not_dot no, num, Option.map_some, ← tail]
    · rw [run, ite_eq_left d, code.digits, call, code.finish]
  · refine ⟨u, a, by omega, h', fun q _ => fr.reg q (by simp), .inl ⟨?_, ?_⟩⟩
    · rw [not_dot no, reference_none cur.ok d]; rfl
    · rw [run, ite_eq_right d]

verify_pc 5608 .. 5668

theorem editRef : RefCode 5608 11304 5672 5640 5632 := by
  refine ⟨?_, fun _ s => more (at5640 s), ?_, fun _ s => more (at5632 s), fun _ s => more (at5636 s)⟩
  · test_chain 5608 to 5632
  · change DropOne 5644 5672
    drop_one 5644 to 5672

verify_pc 5808 .. 5868

theorem firstRef : RefCode 5808 10872 5872 5840 5832 := by
  refine ⟨?_, fun _ s => more (at5840 s), ?_, fun _ s => more (at5832 s), fun _ s => more (at5836 s)⟩
  · test_chain 5808 to 5832
  · change DropOne 5844 5872
    drop_one 5844 to 5872

verify_pc 5944 .. 6004

theorem lastRef : RefCode 5944 10872 6008 5976 5968 := by
  refine ⟨?_, fun _ s => more (at5976 s), ?_, fun _ s => more (at5968 s), fun _ s => more (at5972 s)⟩
  · test_chain 5944 to 5968
  · change DropOne 5980 6008
    drop_one 5980 to 6008

end GWBasic.Proofs.Interactive.Entry.Flow
