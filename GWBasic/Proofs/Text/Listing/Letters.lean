import GWBasic.Proofs.Text.Packed
import GWBasic.Proofs.Text.Display

/-! A sequence of immediate writes inside the line printer. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing

open Core AArch64
open Kraken.AArch64 (XReg)

def Message (pc dst : Int64) (bs : List UInt8) : Prop :=
  ∀ (s : CPU.State) (gas : Nat), ∃ t, Frame s t [.X0,.X30] ∧
      exec (gas + 3 * bs.length) pc s = output bs (exec gas dst t)

theorem Message.frame {pc dst bs} (msg : Message pc dst bs) (s : CPU.State) (gas : Nat) :
    ∃ t, Frame s t [.X0,.X30] ∧
      exec (gas + 3 * bs.length) pc s = output bs (exec gas dst t) := msg s gas

theorem Message.done (pc : Int64) : Message pc pc [] :=
  fun _ _ => ⟨_, Frame.refl, rfl⟩

theorem Message.byte {pc dst b bs}
    (load : ∀ s, Text.Block.atInstruction pc s =
      .ok (.internal, located (pc + 4) (s.put .X0 (CPU.widen b))))
    (bl : ∀ s, Text.Block.atInstruction (pc + 4) s =
      .ok (.internal, located textpc%L.device_put (s.put .X30 (pc + 8).toUInt64.toBitVec)))
    (loadOk : (region.cut pc || pc == Text.ImageIndex.pollPC) = false)
    (callOk : (region.cut (pc+4) || pc+4 == Text.ImageIndex.pollPC) = false)
    (tail : Message (pc+8) dst bs) : Message pc dst (b::bs) := by
  intro s gas
  let t := (s.put .X0 (CPU.widen b)).put .X30 (pc+8).toUInt64.toBitVec
  have ht : Frame s t [.X0,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have addr : CPU.returnPC t .X30 = pc+8 := by
    rw [CPU.returnPC, show t.get .X30 = (pc+8).toUInt64.toBitVec by
      unfold t; rw [get_put, ite_eq_left rfl]]
  have char : CPU.byte (t.get .X0) = b := by simp [t, get_put, CPU.byte, CPU.widen]
  have put : exec (gas + 3 * bs.length + 1) textpc%L.device_put t =
      .impure (.writeByte b) fun _ => exec (gas + 3 * bs.length) (pc+8) t := by
    unfold exec
    rw [Text.Block.put _ _ (by decide +kernel), char, addr]
  obtain ⟨u, hu, eq⟩ := tail t gas
  refine ⟨u, ht.trans hu, ?_⟩
  rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, more (load _) loadOk, more (bl _) callOk, put, eq]
  rfl


open Interpreter (Keyword keywords textKeywords)

def bare (name : String) := ["SEG","CHR","STRING","MID","STR","INKEY","SPC"].contains name

def finish (name : String) : Int64 :=
  if bare name then textpc%L.listName else textpc%L.afterToken

def pcOf (endPC : Int64) (hit : Option Keyword) : Int64 :=
  hit.elim endPC (finish ·.word)

def letters (hit : Option Keyword) : List UInt8 :=
  hit.elim [] (encoded ·.word)

def lookup (b : UInt8) (ks : List Keyword) :=
  ks.find? (fun k => k.token.toUInt8 == b)

inductive Checks (endPC : Int64) : Int64 → List Keyword → Prop where
  | done : Checks endPC endPC []
  | cons {pc branch next : Int64} {k : Keyword} {ks}
      (cmp : ∀ s, Text.Block.atInstruction pc s =
        .ok (.internal, located (pc+4) (compared s .X1 (CPU.widen k.token.toUInt8))))
      (jne : ∀ s, Text.Block.atInstruction (pc+4) s =
        .ok (.internal, located (if !s.equal then next else pc+8) s))
      (say : Message (pc+8) branch (encoded k.word))
      (exit : ∀ s, Text.Block.atInstruction branch s = .ok (.internal, located (finish k.word) s))
      (testOk : (region.cut pc || pc == Text.ImageIndex.pollPC) = false)
      (jumpOk : (region.cut (pc+4) || pc+4 == Text.ImageIndex.pollPC) = false)
      (exitOk : (region.cut branch || branch == Text.ImageIndex.pollPC) = false)
      (tail : Checks endPC next ks) : Checks endPC pc (k::ks)

theorem Checks.run {pc endPC ks} (h : Checks endPC pc ks)
    (bound : ∀ k ∈ ks, (encoded k.word).length ≤ 6) {b : UInt8} {s : CPU.State}
    (val : s.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t [.X0,.X30] ∧
      exec (gas+19+2*ks.length) pc s =
        output (letters (lookup b ks)) (exec g (pcOf endPC (lookup b ks)) t) := by
  induction h generalizing s with
  | done => exact ⟨gas+19,s,by omega,Frame.refl,rfl⟩
  | @cons pc branch next k ks cmp jne say exit testOk jumpOk exitOk _ ih =>
    let a := compared s .X1 (CPU.widen k.token.toUInt8)
    have fr : Frame s a [] := Frame.refl.cmp
    have same : (CPU.widen b == CPU.widen k.token.toUInt8) = (k.token.toUInt8 == b) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, beq_iff_eq, eq_comm]
      constructor
      · intro p
        have inverse (x : UInt8) : CPU.byte (CPU.widen x) = x := by simp [CPU.byte, CPU.widen]
        simpa only [inverse] using congrArg CPU.byte p
      · exact congrArg _
    rw [List.length_cons,Nat.mul_succ,← Nat.add_assoc, more (cmp _) testOk,more (jne _) jumpOk,
      compared_eq,val,same,lookup,List.find?_cons]
    cases test : k.token.toUInt8 == b with
    | false =>
      obtain ⟨g,t,left,keep,eq⟩ := ih (fun x mem => bound x (List.mem_cons_of_mem k mem))
        ((fr.reg _ (by decide)).trans val)
      exact ⟨g,t,left,(fr.weaken (by decide)).trans keep,eq⟩
    | true =>
      have len := bound k (by simp)
      obtain ⟨g,eq⟩ : ∃ g, gas+19+2*ks.length = g+1+3*(encoded k.word).length :=
        ⟨gas+18+2*ks.length-3*(encoded k.word).length,by omega⟩
      obtain ⟨t,keep,path⟩ := say a (g+1)
      rw [eq]
      rw [more (exit _) exitOk] at path
      exact ⟨g,t,by omega,(fr.weaken (by decide)).trans keep,path⟩

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing
