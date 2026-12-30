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

theorem banks (dest : m.get .X2 = .ofNat 64 (slot i kind)) :
    (¬564 ≤ m.get .X2 ↔ kind = .integer) ∧ (668 ≤ m.get .X2 ↔ kind = .double) := by
  simp only [dest, BitVec.le_def, BitVec.toNat_ofNat]
  change (¬564 ≤ slot i kind % 2^64 ↔ _) ∧ (668 ≤ slot i kind % 2^64 ↔ _)
  cases kind <;> simp [slot] <;> omega

verify_pc L.counterWidth .. L.counterWidth_28
verify_pc L.converted

private theorem selectWidth (dest : m.get .X2 = .ofNat 64 (slot i kind)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+8) pc%L.counterWidth m = exec g (CPU.returnPC m .X30) t ∧
      Frame m t [.X8] ∧ t.get .X8 = width kind := by
  obtain ⟨int, double⟩ := banks dest
  execute_pc L.counterWidth .. L.counterWidth_8
  have test : (!(compared (m.put .X8 2) .X2 564).ge) = true ↔ kind = .integer := by
    rw [compared_ge, Bool.not_eq_true', decide_eq_false_iff_not, get_put, ite_eq_right (by decide), int]
  by_cases eq : kind = .integer
  · rw [ite_eq_left (test.mpr eq), eq,more (step%L.converted _)]
    simp only [CPU.returnPC,get_compared,get_put,ite_false,reduceCtorEq]
    exact ⟨_, _, by omega, rfl, (Frame.refl.put (by decide)).cmp, by simp [get_put, get_compared]; rfl⟩
  rw [ite_eq_right (mt test.mp eq)]
  execute_pc L.counterWidth_12 .. L.counterWidth_20
  simp only [compared_ge, get_compared, get_put, ite_false, reduceCtorEq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  cases kind with
  | integer => contradiction
  | single =>
    rw [ite_eq_left (mt double.mp (by decide)),more (step%L.converted _)]
    simp only [CPU.returnPC,get_compared,get_put,ite_false,reduceCtorEq]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · simp [get_put, get_compared]; rfl
  | double =>
    rw [ite_eq_right (not_not_intro (double.mpr rfl)), more (step%L.counterWidth_24 _),more (step%L.counterWidth_28 _)]
    simp only [CPU.returnPC,get_compared,get_put,ite_false,reduceCtorEq]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · simp [get_put]; rfl

/-- The three numeric banks determine the storage width for INPUT
and the loop counter. X2 continues to hold the destination. -/
theorem counterWidth (dest : m.get .X2 = .ofNat 64 (slot i kind)) (pc : Int64) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+8) pc%L.counterWidth (m.put .X30 pc.toUInt64.toBitVec) =
      exec g pc t ∧ Frame m t [.X30,.X8] ∧ t.get .X8 = width kind := by
  let a := m.put .X30 pc.toUInt64.toBitVec
  have link : Frame m a [.X30] := Frame.refl.put (by decide)
  obtain ⟨g,t,left,run,fr,kind⟩ := selectWidth ((link.reg _ (by decide)).trans dest) gas
  rw [show CPU.returnPC a .X30 = pc by unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl]] at run
  exact ⟨g,t,left,run,(link.weaken (by decide)).trans (fr.weaken (by decide)),kind⟩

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
  refine ⟨h.capacity, (write.reg _ (by decide)).trans h.current, ?_, ?_, ?_, ?_, ?_⟩
  · rw [write.reg _ (by decide)]
    exact h.limit
  · apply write.preserve (by omega) h.listing
    · rw [program_size]; omega
    · exact .inr bound
  · apply write.preserve (by omega) h.idle (by decide)
    right
    rw [Packed.size, storageValue_kind, typed]
    cases kind <;> simp [slot, bytes] <;> omega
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

theorem preserve {endAt cap : Nat} (h : Status s p stop m) (cur : Cursor endAt xs m cap)
    (converted : outcome (input.coerceTo kind) = some v) (write : Write m t i kind v) :
    Status (Spec.store s (name i kind) v) p stop t ∧ Cursor endAt xs t cap := by
  have assigned : outcome (Spec.assign s.work.vars (name i kind) input) =
      some (Spec.store s (name i kind) v).work.vars := by
    rw [Spec.assign, show (name i kind).kind = kind from rfl]
    generalize input.coerceTo kind = result at converted ⊢
    induction result with
    | ok w => cases converted; rfl
    | error => contradiction
    | overflow _ ih | divisionByZero _ ih => exact ih converted
  have a := h.active
  have bound := fits (coerced_kind converted) i
  refine ⟨⟨⟨⟨a.valid.toListing,a.valid.size,a.valid.order,a.valid.current,a.valid.plain⟩,
    update a.stored assigned converted write, (write.reg _ (by decide)).trans a.limit,
    a.width, (write.reg _ (by decide)).trans a.column, (write.reg _ (by decide)).trans a.direct,
    a.frames.preserve ?_, ?_⟩, h.place.keep (write.reg _ (by decide)) rfl, h.source⟩,
    ⟨cur.toBuffer.preserve ?_, (write.reg _ (by decide)).trans cur.ptr,
      (write.reg _ (by decide)).trans cur.val⟩⟩
  · intro j bs buf area
    apply write.preserve (by omega) buf (by omega)
    rw [Packed.size,storageValue_kind,coerced_kind converted]
    cases kind <;> simp [slot,bytes] <;> omega
  · intro n eq
    exact ⟨(a.location n eq).1, (write.reg _ (by decide)).trans (a.location n eq).2⟩
  · intro j bs buf low high
    apply write.preserve (by omega) buf (by omega)
    omega

end GWBasic.Proofs.Interactive.Entry.Flow.Assignment
