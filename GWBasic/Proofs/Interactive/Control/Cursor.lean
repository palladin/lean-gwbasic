import GWBasic.Proofs.Interactive.Control.State

/-! A statement cursor is measured backward from the terminating
zero. Taking any token suffix leaves the same end address. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token spaces)
open Store (CodeOK tag tag_ok)

abbrev packed (ts : Code) := ts.flatMap tokenBytes
abbrev size (ts : Code) := (packed ts).length
def head (ts : Code) := (packed ts).headD 0
def address (stop : Nat) (ts : Code) := stop - size ts

variable {m t : CPU.State} {stop i : Nat} {xs ys : Code} {x : Token} {rs : List XReg}

theorem size_cons (x : Token) (xs : Code) : size (x :: xs) = (tokenBytes x).length + size xs :=
  List.length_append

theorem size_append (xs ys : Code) : size (xs ++ ys) = size xs + size ys := by
  simp only [size, packed, List.flatMap_append, List.length_append]

theorem size_le (suffix : ys <:+ xs) : size ys ≤ size xs := by
  obtain ⟨pre, rfl⟩ := suffix
  rw [size_append]; omega

theorem head_cons (x : Token) (xs : Code) : head (x :: xs) = tag x := by
  have pos : 0 < (tokenBytes x).length := by
    rw [token_size]
    cases x with
    | numeric v => cases v <;> simp [Token.size]
    | _ => simp [Token.size]
  unfold head tag packed
  rw [List.flatMap_cons]
  cases eq : tokenBytes x with
  | nil => rw [eq] at pos; contradiction
  | cons => rfl

theorem head_zero (ok : CodeOK xs) : head xs = 0 ↔ xs = [] := by
  cases xs with
  | nil => exact iff_of_true rfl rfl
  | cons x xs =>
    rw [head_cons]
    simp [(tag_ok ok).1]

theorem space_bytes (ok : CodeOK xs) :
    afterSpaces (packed xs) = packed (spaces xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = .char ' '
    · subst x
      simpa [spaces, packed, tokenBytes, afterSpaces] using ih ok.tail
    have ne := mt (tag_ok ok).2.2.mp h
    unfold tag at ne
    rw [spaces, List.dropWhile_cons, ite_eq_right (by simpa using h)]
    unfold afterSpaces packed
    rw [List.flatMap_cons]
    cases eq : tokenBytes x with
    | nil =>
      have := (tag_ok ok).2.1
      rw [eq, List.length_nil] at this; omega
    | cons b bs =>
      rw [eq, List.headD_cons] at ne
      simp [ne]

theorem leading_size (ok : CodeOK xs) : leading (packed xs) + size (spaces xs) = size xs := by
  have eq := congrArg List.length
    (List.takeWhile_append_dropWhile (p := (· == (32 : UInt8))) (l := packed xs))
  rw [List.length_append] at eq
  change leading (packed xs) + (afterSpaces (packed xs)).length = size xs at eq
  rw [space_bytes ok] at eq
  exact eq

structure Buffer (stop : Nat) (xs : Code) (m : CPU.State) : Prop where
  ok : CodeOK xs
  bound : size xs ≤ 2295
  lo : 1024 + size xs ≤ stop
  hi : stop < 64000
  bytes : bytesAt m (address stop xs) (packed xs ++ [0])

structure Cursor (stop : Nat) (xs : Code) (m : CPU.State) : Prop extends Buffer stop xs m where
  ptr : m.get .X4 = .ofNat 64 (address stop xs)
  val : m.get .X1 = CPU.widen (head xs)

theorem Buffer.fits (h : Buffer stop xs m) : address stop xs < 65536 := by
  have := h.hi
  unfold address
  omega

theorem Buffer.atStart (ok : CodeOK xs) (bound : size xs ≤ 2295) (lo : 1024 ≤ i)
    (hi : i + size xs < 64000) (buf : bytesAt m i (packed xs ++ [0])) :
    Buffer (i+size xs) xs m :=
  ⟨ok, bound, by omega, hi, by rwa [address, Nat.add_sub_cancel]⟩

theorem Buffer.endAt (h : Buffer stop xs m) : address stop xs + size xs = stop :=
  Nat.sub_add_cancel (by have := h.lo; omega)

theorem Buffer.suffix (h : Buffer stop xs m) (suffix : ys <:+ xs) : Buffer stop ys m := by
  have le := size_le suffix
  refine ⟨h.ok.sub suffix.subset, Nat.le_trans le h.bound, by have := h.lo; omega, h.hi, ?_⟩
  obtain ⟨pre, rfl⟩ := suffix
  have bytes := h.bytes
  rw [show packed (pre ++ ys) = packed pre ++ packed ys from List.flatMap_append,
    List.append_assoc, bytesAt.append] at bytes
  have eq : address stop (pre ++ ys) + (packed pre).length = address stop ys := by
    have room := h.lo
    unfold address
    rw [size_append] at room ⊢
    change stop - (size pre + size ys) + size pre = _
    omega
  rw [← eq]
  exact bytes.2

theorem Buffer.tail (h : Buffer stop (x :: xs) m) : Buffer stop xs m :=
  h.suffix (List.suffix_cons _ _)

theorem Buffer.spaces (h : Buffer stop xs m) : Buffer stop (Spec.spaces xs) m :=
  h.suffix (List.dropWhile_suffix _)

theorem Buffer.keep (h : Buffer stop xs m) (mem : t.mem = m.mem) : Buffer stop xs t :=
  ⟨h.ok, h.bound, h.lo, h.hi, h.bytes.same mem⟩

theorem Buffer.read (h : Buffer stop xs m) :
    m.read (.ofNat 64 (address stop xs)) = head xs := by
  have buf := h.bytes
  unfold head
  cases eq : packed xs <;> rw [eq] at buf <;> exact (bytesAt.cons.mp buf).1

theorem Buffer.spaceAddress (h : Buffer stop xs m) :
    address stop xs + leading (packed xs) = address stop (Spec.spaces xs) := by
  have := leading_size h.ok
  have := h.lo
  unfold address
  omega

theorem Buffer.step (h : Buffer stop (x :: xs) m) :
    address stop (x :: xs) + (tokenBytes x).length = address stop xs := by
  have room := h.lo
  unfold address
  rw [size_cons] at room ⊢
  omega

/-- Incrementing X4 consumes one token only when its encoding is one byte.
Numeric tokens require a separate read of the payload. -/
theorem Buffer.nextPtr (h : Buffer stop (x :: xs) m)
    (ptr : m.get .X4 = .ofNat 64 (address stop (x :: xs))) (one : (tokenBytes x).length = 1) :
    m.get .X4 + 1 = .ofNat 64 (address stop xs) := by
  have step := h.step
  rw [one] at step
  rw [ptr, ← step, BitVec.ofNat_add]; rfl

theorem Cursor.keep (h : Cursor stop xs m) (fr : Frame m t rs)
    (ptr : XReg.X4 ∉ rs := by decide) (val : XReg.X1 ∉ rs := by decide) :
    Cursor stop xs t :=
  ⟨h.toBuffer.keep fr.mem, (fr.reg _ ptr).trans h.ptr, (fr.reg _ val).trans h.val⟩

theorem Cursor.skip {pc dst} (loop : Spaces pc dst) (gas : Nat) (h : Buffer stop xs m)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) :
    ∃ t, exec (gas+4+leading (packed xs)*6) pc m = exec gas dst t ∧
      Frame m t [.X27, .X1, .X4] ∧ Cursor stop (spaces xs) t := by
  have hi := h.hi
  have endAt := h.endAt
  obtain ⟨t, mem, kept, ptr, first, run⟩ := loop.run gas
    (by change address stop xs + size xs < 65536; omega) h.bytes pos
  rw [h.spaceAddress] at ptr
  rw [space_bytes h.ok] at first
  exact ⟨_, run, ⟨mem, kept⟩, h.spaces.keep mem, ptr, first⟩

end GWBasic.Proofs.Interactive.Entry.Flow
