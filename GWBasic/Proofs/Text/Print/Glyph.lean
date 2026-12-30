import GWBasic.Proofs.Text.Print.Output
import GWBasic.Proofs.Text.Message
import GWBasic.Proofs.Interactive.Store.Find

/-! Each successful branch of the CP437 tree emits the UTF-8 bytes for one BASIC character and returns to displayNext. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Entry.Extended.Diagnostic (Message exec more region)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs cs : List UInt8} {b : UInt8} {rs : List XReg}


def glyph (i : Nat) := encoded (String.singleton (displayChar (Char.ofNat i)))

def Draw (pc : Int64) (i depth : Nat) : Prop :=
  ∀ (s : CPU.State), s.get .X0 = .ofNat 64 i → ∃ t, Frame s t [.X0,.X30] ∧
    exec (2*depth + 3*(glyph i).length + 1) pc s =
      output (glyph i) (exec 0 textpc%L.displayNext t)

def Tree (pc : Int64) (lo depth : Nat) : Prop :=
  ∀ i, lo ≤ i → i < lo + 2^depth → i < 256 → Draw pc i depth

theorem leaf (pc dst : Int64) (i : Nat) (bs : List UInt8)
    (bytes : glyph i = bs) (msg : Message pc dst bs)
    (jump : ∀ s, Block.atInstruction dst s = .ok (.internal,located textpc%L.displayNext s))
    (ok : (region.cut dst || dst == ImageIndex.pollPC) = false) :
    Tree pc i 0 := by
  intro j lo hi _ s _
  have : j = i := by omega
  subst j
  obtain ⟨t,fr,run⟩ := msg s 1
  refine ⟨t,fr,?_⟩
  rw [bytes,show 2*0+3*bs.length+1 = 1+3*bs.length by omega,run,more (jump t) ok]

theorem fork (pc upper : Int64) (lo depth : Nat)
    (cmp : ∀ s, Block.atInstruction pc s =
      .ok (.internal,located (pc+4) (compared s .X0 (.ofNat 64 (lo+2^depth)))))
    (branch : ∀ s, Block.atInstruction (pc+4) s =
      .ok (.internal,located (if s.ge then upper else pc+8) s))
    (ok : (region.cut pc || pc == ImageIndex.pollPC) = false)
    (next : (region.cut (pc+4) || pc+4 == ImageIndex.pollPC) = false)
    (bound : lo+2^depth ≤ 256)
    (left : Tree (pc+8) lo depth) (right : Tree upper (lo+2^depth) depth) :
    Tree pc lo (depth+1) := by
  intro i low high fit s val
  rw [Nat.pow_succ] at high
  let t := compared s .X0 (.ofNat 64 (lo+2^depth))
  have fr : Frame s t [.X0,.X30] := Frame.refl.cmp
  have cond : t.ge = true ↔ lo+2^depth ≤ i := by
    rw [compared_ge,val,decide_eq_true_eq]
    exact Entry.Store.ofNat_ge (by omega) (by omega)
  have pick : Draw (if t.ge then upper else pc+8) i depth := by
    by_cases h : lo+2^depth ≤ i
    · rw [ite_eq_left (cond.mpr h)]
      exact right i h (by omega) fit
    · rw [ite_eq_right (mt cond.mp h)]
      exact left i low (by omega) fit
  obtain ⟨u,last,run⟩ := pick t val
  refine ⟨u,fr.trans last,?_⟩
  rw [show 2*(depth+1)+3*(glyph i).length+1 = 2*depth+3*(glyph i).length+1+1+1 by omega,
    more (cmp s) ok,more (branch t) next,run]

end GWBasic.Proofs.Text.Print
