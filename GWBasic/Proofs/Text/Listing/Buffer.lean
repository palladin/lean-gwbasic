import GWBasic.Proofs.Text.Control.Tokens
import GWBasic.Proofs.Interactive.Display.Scratch

/-! A record being listed. A cursor can only advance to a suffix of the
record. Decimal formatting may overwrite the scratch area above it. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing

open Core AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword)
open Flow (packed size head address size_cons head_cons)
open Text.Control (Tokens)
open Text.Record (unpack unpackToken)
open Store.Extended (CodeOK tag printable_byte)

variable {m t : CPU.State} {stop gas reserve : Nat} {xs ys : Code} {x : Token}

abbrev savedRegs : List XReg := [.X9, .X8, .X11, .X12, .X13, .X24]
abbrev Saved (s t : CPU.State) := Scratch 65408 s t savedRegs

structure Buffer (stop : Nat) (xs : Code) (m : CPU.State) : Prop where
  tokens : Tokens xs
  lo : Flow.size xs ≤ stop
  hi : stop < 61440
  bytes : bytesAt m (address stop xs) (packed xs ++ [0])

theorem Buffer.fits (h : Buffer stop xs m) : address stop xs < 65536 := by
  have := h.hi
  unfold address
  omega

theorem Buffer.endAt (h : Buffer stop xs m) : address stop xs + Flow.size xs = stop :=
  Nat.sub_add_cancel h.lo

theorem Buffer.tail (h : Buffer stop (x :: xs) m) : Buffer stop xs m := by
  have room := h.lo
  rw [size_cons] at room
  refine ⟨h.tokens.tail, by omega, h.hi, ?_⟩
  have buf := h.bytes
  rw [show packed (x :: xs) = tokenBytes x ++ packed xs from List.flatMap_cons,
    List.append_assoc, bytesAt.append] at buf
  rw [show address stop xs = address stop (x :: xs) + (tokenBytes x).length by
    unfold address; rw [size_cons]; omega]
  exact buf.2

theorem Buffer.keep (h : Buffer stop xs m) (mem : t.mem = m.mem) : Buffer stop xs t :=
  ⟨h.tokens,h.lo,h.hi,h.bytes.same mem⟩

theorem Buffer.saved (h : Buffer stop xs m) (keep : Saved m t) : Buffer stop xs t := by
  refine ⟨h.tokens,h.lo,h.hi,keep.low h.bytes ?_⟩
  rw [List.length_append, List.length_singleton, ← Nat.add_assoc, h.endAt]
  have := h.hi
  omega

theorem Buffer.read (h : Buffer stop xs m) : m.read (.ofNat 64 (address stop xs)) = head xs := by
  have buf := h.bytes
  unfold head
  cases eq : packed xs <;> rw [eq] at buf <;> exact (bytesAt.cons.mp buf).1

theorem Buffer.step (h : Buffer stop (x :: xs) m) :
    address stop (x :: xs) + (tokenBytes x).length = address stop xs := by
  have room := h.lo
  unfold address
  rw [size_cons] at room ⊢
  omega

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing
