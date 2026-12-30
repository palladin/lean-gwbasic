import GWBasic.Proofs.Text.Files.Return

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

/-- X1 and X2 delimit a filename in the original line. -/
def spelling (bytes : List UInt8) := String.ofList (bytes.map (Char.ofNat ·.toNat))

def reply (line : List UInt8) (i j : Nat) (verb : UInt8) : Command :=
  let name := spelling ((line.drop i).take (j-i))
  if i = j then .badName else if verb = 1 then .load name else .save name

def Valid (verb : UInt8) : Prop := verb = 1 ∨ verb = 2

theorem spend (n : Nat) (h : n ≤ gas := by omega) : ∃ rest, gas = rest+n :=
  ⟨gas-n, by omega⟩

theorem ordinary (fuel : 4 ≤ gas) :
    run line gas 4436 i j k verb b f = .ok .ordinary := by
  obtain ⟨n,rfl⟩ := spend 4 fuel
  rw [ordinaryResult, ordinaryRet, ret, finished]
  rfl

theorem needName (fuel : 4 ≤ gas) :
    run line gas 4444 i j k verb b f = .ok .missing := by
  obtain ⟨n,rfl⟩ := spend 4 fuel
  rw [missingResult, missingRet, ret, finished]
  rfl

theorem badOption (fuel : 3 ≤ gas) :
    run line gas 4460 i j k verb b f = .ok .syntax := by
  obtain ⟨n,rfl⟩ := spend 3 fuel
  rw [syntaxResult, ret, finished]
  rfl

theorem answer (op : Valid verb) (lo : i ≤ capacity) (hi : j ≤ capacity) (fuel : 6 ≤ gas) :
    run line gas 4420 i j k verb b f = .ok (reply line i j verb) := by
  obtain ⟨n,rfl⟩ := spend 6 fuel
  rw [emptyName lo hi, reply]
  by_cases eq : i = j
  · rw [ite_eq_left eq, emptyResult, emptyRet, ret, finished]
    simp only [eq, ↓reduceIte]
    rfl
  · rw [ite_eq_right eq, recognized, recognizedRet, ret, finished]
    have index (m : Nat) (bound : m ≤ capacity) : m.toUInt64.toNat = m := by
      unfold capacity at bound
      change m % 2^64 = m
      omega
    rcases op with rfl | rfl
    · change Except.ok (Command.load (spelling ((line.drop i.toUInt64.toNat).take
        (j.toUInt64.toNat - i.toUInt64.toNat)))) = _
      rw [index i lo, index j hi]
      simp only [eq, ↓reduceIte]
    · change Except.ok (Command.save (spelling ((line.drop i.toUInt64.toNat).take
        (j.toUInt64.toNat - i.toUInt64.toNat)))) = _
      rw [index i lo, index j hi]
      simp only [eq, ↓reduceIte]
      rfl

/-- An unread suffix, including a mapped zero after the last byte. -/
structure Input (line : List UInt8) (n : Nat) (xs : List UInt8) : Prop where
  ok : LineOK line
  fits : n ≤ line.length
  rest : line.drop n = xs

namespace Input

variable {xs : List UInt8} {x : UInt8}

theorem smaller (h : Input line i xs) : i ≤ capacity := Nat.le_trans h.fits h.ok.bound

theorem read (h : Input line i (x::xs)) : line[i]?.getD 0 = x := by
  rw [← List.head?_drop, h.rest]
  rfl

theorem zero (h : Input line i []) : line[i]?.getD 0 = 0 := by
  rw [← List.head?_drop, h.rest]
  rfl

theorem nonzero (h : Input line i (x::xs)) : x ≠ 0 := by
  have mem : x ∈ line := List.mem_of_mem_drop (l := line) (i := i) (a := x) (by rw [h.rest];simp)
  have := h.ok.printable x mem
  intro eq
  subst x
  contradiction

theorem more (h : Input line i (x::xs)) : Input line (i+1) xs := by
  refine ⟨h.ok, ?_, ?_⟩
  · have := congrArg List.length h.rest
    rw [List.length_drop, List.length_cons] at this
    omega
  · rw [← List.drop_drop, h.rest]
    rfl

end Input

end GWBasic.Proofs.Text.Files.Parser
