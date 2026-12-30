import GWBasic.Proofs.Text.Segment.Finish
import GWBasic.Proofs.Text.Evaluation.Check

/-! Check the SEG marker and distinguish an omitted segment from an explicit expression. -/

namespace GWBasic.Proofs.Text.Segment

open Evaluation

open Expression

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

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}

variable {seg : Option Nat} {e : MachineData}
open ImageIndex (opcode)


theorem arguments (h : Focus w env shadow r loc lines last n xs textpc%L.defCommand_16 s m)
    (enough : 131510000 ≤ gas) :
    Matches (Related P) (argument w env pending loc lines (rest xs) (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,_,hf,eq⟩ := h.test 61 textpc%L.readSegment textpc%L.defCommand_24
    (textstep%L.defCommand_16 _) (fun a => textstep%L.defCommand_20 a) j
  rw [eq]
  by_cases test : head xs = 61
  · rw [ite_eq_left test] at hf
    obtain ⟨ts,rfl⟩ := Control.Path.symbol hf.input.toTail.toTokens test
    obtain ⟨input,used,first⟩ := hf.input.punct (by decide)
    have cost := skipNext hf.input.toTail
    obtain ⟨i,rfl⟩ := splitGas j (skipCost ts)
    obtain ⟨b,d,_,ha,path⟩ := hf.advance input used (dst:=textpc%L.readSegment_4)
      (textstep%L.readSegment _) i
    rw [path,first,←used.next]
    exact read ha (trimmed hf.input.toTail.toTokens.tail).symm (Nat.le_trans (Evaluation.bound input) (by omega))
  · rw [ite_eq_right test] at hf
    unfold argument
    split
    · rename_i eq
      exact False.elim (test ((h.input.toTail.toTokens.begins 61).mpr ⟨_,eq⟩))
    · exact finish (seg:=none) hf (by simp) (by decide) (by omega)

theorem marker (a : Tokens xs) (h : head xs = 158) : ∃ ys, xs = mark 158 :: ys := by
  cases xs with
  | nil => contradiction
  | cons t xs =>
    refine ⟨xs,?_⟩
    rw [head,packed,Statement.first_token] at h
    cases t with
    | keyword k => cases k <;> contradiction
    | char d =>
      have code := Statement.char_code a.ok
      change d.toNat.toUInt8 = 158 at h
      rw [h] at code
      rw [←code];rfl
    | numeric v =>
      cases v <;> simp [Interactive.Entry.Store.Extended.tag,tokenBytes,Spec.Value.kind] at h
    | _ => contradiction

theorem afterSeg (h : Input r (mark 158 :: xs)) :
    Input r (spaces xs) ∧ Consumed (mark 158 :: xs) (spaces xs) := by
  obtain ⟨k,target,cs,ok,start⟩ := h.aligned
  have aligned := Screen.following (target := target) (k := k) ok [] start.symm
    (by decide : 126 < (Char.ofNat 158).toNat)
  have shape : Shape .code (Statement.spelling "SEG" ++ unpack xs) := h.shape
  have tail : Tail r xs := h.toTail.drop shape.step.step.step
  have eq : args (mark 158 :: xs) = Statement.spelling "SEG" ++ args xs := rfl
  refine ⟨⟨tail.spaced,aligned.spaces,space_free _⟩,consumedChar h.toTail.toTokens ?_ rfl⟩
  change (args xs).length < (args (mark 158::xs)).length
  rw [eq,List.length_append,show (Statement.spelling "SEG").length = 3 from rfl];omega

theorem start (h : Focus w env shadow r loc lines last n xs textpc%L.defCommand_4 s m)
    (enough : 131520000 ≤ gas) :
    Matches (Related P) (run w env pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,_,hf,eq⟩ := h.require 158 textpc%L.defCommand_12
    (textstep%L.defCommand_4 _) (fun a => textstep%L.defCommand_8 a) j
  rw [eq]
  by_cases test : head xs = 158
  · rw [ite_eq_left test] at hf
    obtain ⟨ts,rfl⟩ := marker hf.input.toTail.toTokens test
    obtain ⟨input,used⟩ := afterSeg hf.input
    have cost := skipNext hf.input.toTail
    obtain ⟨i,rfl⟩ := splitGas j (skipCost ts)
    obtain ⟨b,d,_,ha,path⟩ := hf.advance input used (dst:=textpc%L.defCommand_16)
      (textstep%L.defCommand_12 _) i
    rw [path,accept hf.input]
    exact arguments ha (by omega)
  · rw [ite_eq_right test] at hf
    rw [reject hf.input test]
    exact hf.active.syntaxError Control.Repair.correction pending (by omega)

end GWBasic.Proofs.Text.Segment
