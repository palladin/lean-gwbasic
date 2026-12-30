import GWBasic.Proofs.Text.Print.Using.Enter
import GWBasic.Proofs.Text.Evaluation.Check

/-! An empty mask is rejected before the semicolon test. A nonempty mask is parsed only after a semicolon. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}
open Expression.Calls (Space Slot)
open Spec.Text (Field)
variable {fmt : Field}

open ImageIndex (opcode codeSize)
variable {pat : Pattern} {off cols col : Nat} {str : String}

open Entry.Flow (head packed size)
open Entry.Store.Extended (CodeOK)
open Entry.Packed (Holds)
open Statement (Fragment Cursor)
open Expression (Stack args rest budget Input Success Top Consumed)
open Expression.Temps (Kept Count skipCost)
open Spec (Code Datum)
open Spec.Session (perform lift)
open Evaluation (Focus)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {stop : Nat} {xs ys raw tail : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}

variable {mask : String} {ls : List Char}

open Expression (address StringAt)


theorem separator (h : Focus w env shadow r loc lines stop n xs textpc%L.usingCommand_20 s m)
    (slot : StringAt m.data p mask) (old : p.toNat < n) (ptr : s.get .X17 = address p)
    (size : s.get .X3 = .ofNat 64 mask.length) (nonempty : mask.isEmpty = false)
    (enough : cost xs + 6002 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (startList w env.width mask (args xs))
      (Evaluation.resume loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.usingCommand_20 _) (j+1)
  let a := compared s .X1 59
  obtain ⟨u,last,k,eq⟩ := hb.step (textstep%L.usingCommand_24 a) j
  have cmp : (!a.equal) = true ↔ head xs ≠ 59 := by
    rw [Bool.not_eq_true',compared_eq,beq_eq_false_iff_ne,h.cursor.head]
    exact not_congr (Entry.Scan.byte_eq (v:=59))
  simp only [cmp,ite_not] at last
  have fr : Frame s a [] := Frame.refl.cmp
  have ready := h.move fr last (kb.trans k)
  rw [eb,eq]
  delta startList
  rw [nonempty]
  by_cases hit : head xs = 59
  · rw [ite_eq_left hit] at ready
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ';'::ts := Control.Path.symbol h.input.toTail.toTokens hit
    rw [(h.input.punct (by decide)).2.2]
    have run := parse (P:=P) (pending:=pending) (gas:=j) ready (slot.keep (kb.trans k)) old
      ((fr.reg _ (by decide)).trans ptr) ((fr.reg _ (by decide)).trans size) (by omega)
    simp only [Action.bind]
    exact run
  rw [ite_eq_right hit] at ready
  have no : ¬∃ ts, args xs = .char ';'::ts := mt (h.input.toTail.toTokens.begins 59).mpr hit
  have := Print.base (xs:=xs)
  split
  · rename_i ts e;exact (no ⟨ts,e⟩).elim
  exact ready.active.syntaxError Control.Repair.correction pending (by omega)

theorem checkMask (h : Focus w env shadow r loc lines stop n xs textpc%L.usingCommand_16 s m)
    (slot : StringAt m.data p mask) (old : p.toNat < n) (ptr : s.get .X17 = address p)
    (size : s.get .X3 = .ofNat 64 mask.length) (enough : cost xs + 6003 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (startList w env.width mask (args xs))
      (Evaluation.resume loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 1
  obtain ⟨u,last,k,eq⟩ := h.machine.step (textstep%L.usingCommand_16 s) j
  simp only [Terminal.zero (by have := slot.short;omega) size] at last
  have ready := h.move (rs:=[]) .refl last k
  rw [eq]
  by_cases z : mask.length = 0
  · rw [ite_eq_left z] at ready
    have := Print.base (xs:=xs)
    delta startList
    rw [show mask.isEmpty = true by simpa using z]
    exact ready.active.fail Control.Repair.correction .illegal pending (by omega)
  rw [ite_eq_right z] at ready
  exact separator ready (slot.keep k) old ptr size (by simpa using z) (by omega)

end GWBasic.Proofs.Text.Print.Using
