import GWBasic.Proofs.Text.Defaults.Letter
import GWBasic.Proofs.Text.Control.NextChar

/-! The two letter tests subtract 65 and use an unsigned comparison.
Budgeting per remaining byte pays for each skip of a run of spaces. -/

namespace GWBasic.Proofs.Text.Defaults

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Screen (Aligned Edge)
open Spec.Session (typeLetter typeRange)
open Interactive.Entry.Flow (split_cons head_cons)

variable {i j need n : Nat} {b : UInt8} {c : Char}

open Control.Path
open Interactive.Entry (compared compared_ge compared_eq leading)

verify_text L.defineDouble .. L.defineDouble_56

def allowance (xs : Code) := 2000200+200*(packed xs).length

theorem At.take (h : At w env shadow r loc lines last (.char c :: xs) pc s m)
    (tail : Tail r xs)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar
      (s.put .X30 dst.toUInt64.toBitVec)))
    (budget : allowance (.char c :: xs) ≤ gas + 10)
    (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, allowance (spaces xs) + 180 ≤ g ∧
      At w env shadow r loc lines last (spaces xs) dst t u ∧ Frame s t nextRegs ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  have fit : allowance (spaces xs) + 180 + 7 + leading (packed xs)*5 ≤ gas := by
    have le := tail.toTokens.length
    change leading (packed xs) + (packed (spaces xs)).length = (packed xs).length at le
    unfold allowance at *
    change 2000200+200*((packed xs).length+1) ≤ _ at budget
    omega
  obtain ⟨g,t,u,le,active,fr,cur,same⟩ := callNext (bs := packed xs) (b := c.toNat.toUInt8)
    (dst := dst) h.live h.cur bl fit ordinary
  rw [tail.toTokens.bytes] at cur
  exact ⟨g,t,u,le,⟨active,h.src.keep fr,cur⟩,fr,same⟩

def index (b : UInt8) := CPU.widen b - 65

theorem inRange : ∀ b : UInt8, (index b < 26 ↔ alpha b) ∧
    (alpha b → index b = .ofNat 64 (b.toNat - 65)) := by decide +kernel

theorem first (h : At w env shadow r loc lines last xs textpc%L.defineDouble_4 s m)
    (gas : Nat) :
    ∃ t u, At w env shadow r loc lines last xs
      (if alpha (head xs) then textpc%L.defineDouble_16 else textpc%L.syntax) t u ∧
      t.get .X3 = index (head xs) ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let a := s.put .X3 (s.get .X1 - 65)
  let t := compared a .X3 26
  have fr : Frame s t [.X3] := (Frame.refl.put (by decide)).cmp
  have eq : a.get .X3 = index (head xs) := by
    unfold a
    rw [get_put,ite_eq_left rfl,h.cur.head];rfl
  have cmp : t.ge = true ↔ ¬alpha (head xs) := by
    unfold t
    rw [compared_ge,decide_eq_true_eq,eq,←(inRange _).1,BitVec.le_def,BitVec.lt_def];omega
  have path : exec 3 textpc%L.defineDouble_4 s =
      exec 0 (if alpha (head xs) then textpc%L.defineDouble_16 else textpc%L.syntax) t := by
    rw [more (textstep%L.defineDouble_4 s),more (textstep%L.defineDouble_8 a),
      more (textstep%L.defineDouble_12 t)]
    by_cases test : alpha (head xs)
    · rw [ite_eq_right (mt cmp.mp (fun no => no test)),ite_eq_left test]
    · rw [ite_eq_left (cmp.mpr test),ite_eq_right test]
  obtain ⟨b,now,same⟩ := reach h.live fr path gas
  exact ⟨t,b,⟨now,h.src.keep fr,Control.Reference.keep h.cur fr⟩,eq,same⟩

theorem second (h : At w env shadow r loc lines last xs textpc%L.defineDouble_36 s m)
    (gas : Nat) :
    ∃ t u, At w env shadow r loc lines last xs
      (if alpha (head xs) then textpc%L.defineDouble_48 else textpc%L.syntax) t u ∧
      t.get .X5 = index (head xs) ∧ t.get .X3 = s.get .X3 ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let a := s.put .X5 (s.get .X1 - 65)
  let t := compared a .X5 26
  have fr : Frame s t [.X5] := (Frame.refl.put (by decide)).cmp
  have eq : a.get .X5 = index (head xs) := by
    unfold a
    rw [get_put,ite_eq_left rfl,h.cur.head];rfl
  have cmp : t.ge = true ↔ ¬alpha (head xs) := by
    unfold t
    rw [compared_ge,decide_eq_true_eq,eq,←(inRange _).1,BitVec.le_def,BitVec.lt_def];omega
  have path : exec 3 textpc%L.defineDouble_36 s =
      exec 0 (if alpha (head xs) then textpc%L.defineDouble_48 else textpc%L.syntax) t := by
    rw [more (textstep%L.defineDouble_36 s),more (textstep%L.defineDouble_40 a),
      more (textstep%L.defineDouble_44 t)]
    by_cases test : alpha (head xs)
    · rw [ite_eq_right (mt cmp.mp (fun no => no test)),ite_eq_left test]
    · rw [ite_eq_left (cmp.mpr test),ite_eq_right test]
  obtain ⟨b,now,same⟩ := reach h.live fr path gas
  exact ⟨t,b,⟨now,h.src.keep fr,Control.Reference.keep h.cur fr⟩,eq,fr.reg _ (by decide),same⟩


end GWBasic.Proofs.Text.Defaults
