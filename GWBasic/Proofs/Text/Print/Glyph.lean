import GWBasic.Proofs.Text.Control.Path
import GWBasic.Proofs.Text.Output
import GWBasic.Proofs.Text.Message
import GWBasic.Proofs.Interactive.Store.Find

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame compared compared_ge located encoded)

/-! A symbolic path that emits bytes and stops at gas zero carries the caller's remaining fuel through the same device events. -/

section
open Control.Path (exec)
open Kraken.AArch64 (MachineState)
open Block

variable {m u : MachineState} {s t : CPU.State} {n : Nat} {pc dst : Int64} {bs : List UInt8}
  {b : UInt8}

private theorem early {k : Nat} (h : stop (k+1) s = output bs (stop 0 t)) : False := by
  cases bs with
  | nil => simp [output,stop] at h
  | cons => contradiction

private theorem runOutput {region : Region} (rep : Represents s m)
    (path : run region n s = output bs (stop 0 t)) :
    ∃ u, Represents t u ∧ CPU.PreservesUpper m.data u.data ∧
      ∀ left, physical (left+n) m = output bs (physical left u) := by
  induction n generalizing s m bs with
  | zero =>
    rw [run] at path
    cases bs with
    | cons => contradiction
    | nil =>
      simp [output,stop] at path
      subst t
      exact ⟨m,rep,.refl _,fun _ => rfl⟩
  | succ n ih =>
    rw [run] at path
    split at path
    · exact False.elim (early path)
    rename_i continues
    have ne : s.pc ≠ ImageIndex.pollPC := by intro h; exact continues (by simp [h])
    split at path
    · rename_i u action
      split at path
      · obtain ⟨v,actual,next,frame⟩ := single rep ne action
        obtain ⟨b,last,kept,rest⟩ := ih next path
        refine ⟨b,last,frame.trans kept,fun left => ?_⟩
        rw [←Nat.add_assoc,←rest left,physical,advance,actual]
        rfl
      · exact False.elim (early path)
    · rename_i b u action
      split at path
      · cases bs with
        | nil => contradiction
        | cons a bs =>
          obtain ⟨_,op,k⟩ := Freer.impure.inj path
          have same : b = a := by cases (eq_of_heq op);rfl
          subst a
          have tail : run region n u = output bs (stop 0 t) := congrFun (eq_of_heq k) ()
          obtain ⟨v,actual,next,frame⟩ := single rep ne action
          obtain ⟨c,last,kept,rest⟩ := ih next tail
          refine ⟨c,last,frame.trans kept,fun left => ?_⟩
          rw [←Nat.add_assoc,physical,advance,actual]
          exact congrArg (fun z => output [b] z) (rest left)
      · exact False.elim (early path)
    · exact False.elim (early path)

theorem emitted {region : Region} (rep : Block.Represents (located pc s) m)
    (path : Block.exec region n pc s = output bs (Block.exec region 0 dst t)) (left : Nat) :
    ∃ u, Block.Represents (located dst t) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (left+n) (.running none m) = output bs (Console.cycle .terminal left (.running none u)) := by
  unfold Block.exec at path
  rw [run] at path
  obtain ⟨u,last,kept,same⟩ := runOutput rep path
  exact ⟨u,last,kept,by rw [physical_eq,physical_eq,same]⟩

end

/-! Each successful branch of the CP437 tree emits the UTF-8 bytes for one BASIC character and returns to displayNext. -/

open Entry.Extended.Diagnostic (Message exec more region)
open Kraken.AArch64 (MachineState)

variable {u : MachineState} {s t : CPU.State} {i j : Nat} {pc dst : Int64} {bs : List UInt8}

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
