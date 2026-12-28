import GWBasic.Proofs.Interactive.Assignment.Write
import GWBasic.Proofs.Interactive.Expression.Single

/-! Connect one physical write to a functional update of the scalar
environment. The program and any remaining command tokens are disjoint
from the three banks of scalar slots. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Assignment

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Expression (reserve diagnostic reserve_le)
open Spec.Parser (assignment variableName)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {i : Fin 26} {kind : NumericType} {c : Char}

def name (i : Fin 26) (kind : NumericType) : Spec.Variable :=
  ⟨Char.ofNat (65+i.val), kind⟩

private theorem index (i : Fin 26) : (Char.ofNat (65+i.val)).toNat = 65+i.val := by
  have eq : (65+i.val).toUInt8.toNat = 65+i.val := Nat.mod_eq_of_lt (by omega)
  exact eq ▸ Reader.char_code (65+i.val).toUInt8

theorem slotBound (i : Fin 26) (k : NumericType) : slot i k + bytes k ≤ 1024 := by
  cases k <;> simp [slot, bytes] <;> omega

theorem disjoint {j : Fin 26} {k : NumericType} (ne : name j k ≠ name i kind) :
    slot j k + bytes k ≤ slot i kind ∨ slot i kind + bytes kind ≤ slot j k := by
  have neq : j.val ≠ i.val ∨ k ≠ kind := by
    by_cases eq : j.val = i.val
    · exact .inr (fun e => ne (by rw [e, Fin.ext eq]))
    · exact .inl eq
  cases k <;> cases kind <;> simp [slot, bytes] at neq ⊢ <;> omega

abbrev regs : List XReg := .X30 :: clobbered

abbrev Write (m t : CPU.State) (i : Fin 26) (kind : NumericType) (v : Value) :=
  Writes m t (slot i kind) (valueBytes (storageValue v)) regs

private theorem fits (typed : v.kind = kind) (i : Fin 26) :
    slot i kind + (valueBytes (storageValue v)).length ≤ 1024 := by
  rw [Packed.size, storageValue_kind, typed]
  exact slotBound _ _

variable {w : Spec.Workspace} {after : Values} {input : Value}

theorem update (h : Stored w m)
    (assigned : outcome (Spec.assign w.vars (name i kind) input) = some after)
    (converted : outcome (input.coerceTo kind) = some v) (write : Write m t i kind v) :
    Stored {w with vars := after} t := by
  obtain ⟨read, _, others⟩ := assign_spec assigned
  have eq : after.read (name i kind) = v := Option.some.inj (read.symm.trans converted)
  have typed := coerced_kind converted
  have bound := fits typed i
  have target : scalar {w with vars := after} i kind = storageValue v := congrArg storageValue eq
  have other (j k) (ne : name j k ≠ name i kind) :
      scalar {w with vars := after} j k = scalar w j k := congrArg storageValue (others _ ne)
  have size := h.capacity
  refine ⟨h.capacity, (write.reg _ (by decide)).trans h.current, ?_, ?_, ?_, ?_⟩
  · rw [write.reg _ (by decide)]
    exact h.limit
  · apply write.preserve (by omega) h.listing
    · rw [program_size]; omega
    · exact .inr bound
  · intro j k
    by_cases same : name j k = name i kind
    · rw [name, name, Spec.Variable.mk.injEq] at same
      have letEq := congrArg Char.toNat same.1
      rw [index, index] at letEq
      rw [show j = i from Fin.ext (by omega), same.2, target, storageValue_kind]
      exact typed
    · rw [other _ _ same]; exact h.typed _ _
  · intro j k
    by_cases same : name j k = name i kind
    · rw [name, name, Spec.Variable.mk.injEq] at same
      have letEq := congrArg Char.toNat same.1
      rw [index, index] at letEq
      rw [show j = i from Fin.ext (by omega), same.2, target]
      exact write.bytes (by omega)
    rw [other _ _ same]
    apply write.preserve (by omega) (h.values j k)
    · rw [Packed.size, h.typed]; have := slotBound j k; omega
    · rw [Packed.size, h.typed, Packed.size, storageValue_kind, typed]
      exact disjoint same

theorem preserve (h : Status s p stop m) (cur : Cursor stop xs m)
    (assigned : outcome (Spec.assign s.work.vars (name i kind) input) = some after)
    (converted : outcome (input.coerceTo kind) = some v) (write : Write m t i kind v) :
    Status {s with work.vars := after} p stop t ∧ Cursor stop xs t := by
  have a := h.active
  have bound := fits (coerced_kind converted) i
  refine ⟨⟨⟨⟨a.valid.toListing,a.valid.size,a.valid.order,a.valid.current⟩,
    update a.stored assigned converted write, (write.reg _ (by decide)).trans a.limit,
    a.width, (write.reg _ (by decide)).trans a.column, (write.reg _ (by decide)).trans a.direct,
    ?_⟩, h.place.keep (write.reg _ (by decide)) rfl, h.source⟩,
    ⟨⟨cur.ok, cur.bound, cur.lo, cur.hi, ?_⟩, (write.reg _ (by decide)).trans cur.ptr,
      (write.reg _ (by decide)).trans cur.val⟩⟩
  · intro n eq
    exact ⟨(a.location n eq).1, (write.reg _ (by decide)).trans (a.location n eq).2⟩
  · apply write.preserve (by omega) cur.bytes
    · rw [List.length_append, List.length_singleton, ← Nat.add_assoc, cur.toBuffer.endAt]
      have := cur.hi; omega
    · right
      have := cur.lo
      unfold address
      omega

end GWBasic.Proofs.Interactive.Entry.Flow.Assignment
