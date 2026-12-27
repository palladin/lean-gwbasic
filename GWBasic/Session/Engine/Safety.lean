import GWBasic.Session.Engine.Invariant

namespace GWBasic.Session.Engine

open Kraken.AArch64 (XReg)

/-- Byte PCs are four-byte aligned. Both saved link registers always
point into the quotation, and X27 addresses a mapped workspace byte. -/
def addressOK (size : Nat) (p : Int64) : Bool :=
  decide (0 ≤ p.toInt ∧ p.toInt < 4 * (size : Int) ∧ p.toInt % 4 = 0)

def ordinary (r : XReg) : Prop :=
  r ≠ .X30 ∧ r ≠ .X28 ∧ r ≠ .X25 ∧ r ≠ .X27 ∧ r ≠ .X26 ∧ r ≠ .X18 ∧ r ≠ .X29

instance (r : XReg) : Decidable (ordinary r) := by unfold ordinary; infer_instance

def returnPC (s : State) (r : XReg) := Int64.ofUInt64 (UInt64.ofBitVec (s.get r))

structure Safe (n : Nat) (s : State) : Prop where
  pc : addressOK n s.pc
  lr : addressOK n (returnPC s .X30)
  link : addressOK n (returnPC s .X28)
  base : s.get .X25 = 0
  scratch : mask (s.get .X27) = s.get .X27

variable {n : Nat} {s : State} {p : Int64}

theorem addressOK.next (hp : addressOK n p) (bound : n < 65536)
    (hi : index p + 1 < n) : addressOK n (p + 4) := by
  rw [addressOK, decide_eq_true_eq] at hp ⊢
  unfold index at hi
  rw [Int64.toInt_add]
  change 0 ≤ (p.toInt + 4).bmod (2 ^ 64) ∧
    (p.toInt + 4).bmod (2 ^ 64) < 4 * (n : Int) ∧
    (p.toInt + 4).bmod (2 ^ 64) % 4 = 0
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

theorem Safe.atPC (h : Safe n s) (hp : addressOK n p) : Safe n {s with pc := p} :=
  ⟨hp, h.lr, h.link, h.base, h.scratch⟩

theorem Safe.put (h : Safe n s) {r : XReg} (ok : ordinary r) (v : Word) :
    Safe n (s.put r v) := by
  obtain ⟨a, b, c, d, _⟩ := ok
  exact ⟨h.pc, by simpa [returnPC, State.put, State.get, Std.ExtHashMap.getElem?_insert, a] using h.lr,
    by simpa [returnPC, State.put, State.get, Std.ExtHashMap.getElem?_insert, b] using h.link,
    by simpa [State.put, State.get, Std.ExtHashMap.getElem?_insert, c] using h.base,
    by simpa [State.put, State.get, Std.ExtHashMap.getElem?_insert, d] using h.scratch⟩

theorem Safe.save (h : Safe n s) : Safe n (s.put .X28 (s.get .X30)) := by
  refine ⟨h.pc, ?_, ?_, ?_, ?_⟩
  · simpa [returnPC, State.put, State.get, Std.ExtHashMap.getElem?_insert] using h.lr
  · simpa [returnPC, State.put, State.get] using h.lr
  · simpa [State.put, State.get, Std.ExtHashMap.getElem?_insert] using h.base
  · simpa [State.put, State.get, Std.ExtHashMap.getElem?_insert] using h.scratch

theorem Safe.call (h : Safe n s) (hp : addressOK n p) :
    Safe n (s.put .X30 p.toUInt64.toBitVec) := by
  refine ⟨h.pc, ?_, ?_, ?_, ?_⟩
  · simpa [returnPC, State.put, State.get] using! hp
  · simpa [returnPC, State.put, State.get, Std.ExtHashMap.getElem?_insert] using h.link
  · simpa [State.put, State.get, Std.ExtHashMap.getElem?_insert] using h.base
  · simpa [State.put, State.get, Std.ExtHashMap.getElem?_insert] using h.scratch

theorem Safe.addr (h : Safe n s) (x : Word) : Safe n (s.put .X27 (mask x)) := by
  refine ⟨h.pc, ?_, ?_, ?_, ?_⟩
  · simpa [returnPC, State.put, State.get, Std.ExtHashMap.getElem?_insert] using h.lr
  · simpa [returnPC, State.put, State.get, Std.ExtHashMap.getElem?_insert] using h.link
  · simpa [State.put, State.get, Std.ExtHashMap.getElem?_insert] using h.base
  · simp [State.put, State.get, mask, BitVec.and_assoc]

end GWBasic.Session.Engine
