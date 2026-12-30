import GWBasic.Proofs.Text.Statement.Continue

/-! afterStatement accepts end of line, apostrophe or colon. Empty
statements separated by colons are skipped without extra polls. -/

namespace GWBasic.Proofs.Text.Statement.After

open Core AArch64 Interactive
open Interactive.Entry
open Kraken.AArch64 (MachineState)

verify_text L.afterStatement .. L.afterSeparator_12

def region : Block.Region where
  cut pc := pc == textpc%L.nextStatement || pc == textpc%L.endLine || pc == textpc%L.syntax

noncomputable def exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

def check : List Test.Case :=
  [⟨.eq,0,textpc%L.endLine⟩,⟨.eq,39,textpc%L.nextStatement⟩,⟨.ne,58,textpc%L.syntax⟩]

def moreTests : List Test.Case :=
  [⟨.eq,58,textpc%L.skipSeparator⟩,⟨.eq,0,textpc%L.endLine⟩]

theorem tests : Test.Checks exec .X1 textpc%L.skipSeparator textpc%L.afterStatement check := by
  text_chain L.afterStatement to L.skipSeparator

theorem moreTests_checked : Test.Checks exec .X1 textpc%L.nextStatement textpc%L.afterSeparator moreTests := by
  text_chain L.afterSeparator to L.nextStatement

theorem colon : Drop region textpc%L.skipSeparator textpc%L.afterSeparator := by
  constructor
  · intro gas s; exact more (textstep%L.skipSeparator s)
  · change SpaceLoop exec textpc%L.separatorSpace textpc%L.afterSeparator
    space_steps more (textstep%L.separatorSpace) (textstep%L.separatorSpace_4)
      (textstep%L.separatorSpace_8) (textstep%L.separatorSpace_12)
      (textstep%L.separatorSpace_16) (textstep%L.separatorSpace_20)

def done (b : UInt8) : Int64 := if b = 0 then textpc%L.endLine else textpc%L.nextStatement
def next (b : UInt8) : Int64 := if b = 58 then textpc%L.skipSeparator else done b

theorem table : ∀ b : UInt8,
    Test.select textpc%L.nextStatement (CPU.widen b) moreTests = next b := by decide +kernel

variable {stop gas need : Nat} {s : CPU.State} {bs : List UInt8} {m : MachineState}

theorem loop (cur : Cursor stop bs s) (first : bs.headD 0 ≠ 32)
    (enough : need + 10 * bs.length ≤ gas) :
    ∃ g t, need ≤ g ∧ Frame s t Changes ∧ Cursor stop (skip bs) t ∧
      exec gas (next (bs.headD 0)) s = exec g (done ((skip bs).headD 0)) t := by
  induction bs using (measure (@List.length UInt8)).wf.induction generalizing s gas with
  | h bs ih =>
    by_cases sep : bs.headD 0 = 58
    · cases bs with
      | nil => contradiction
      | cons b bs =>
        change b = 58 at sep
        subst b
        have len := length bs
        rw [List.length_cons] at enough
        obtain ⟨k,rfl⟩ : ∃ k, gas = k+4+4+leading bs*6+1 :=
          ⟨gas-(9+leading bs*6),by omega⟩
        obtain ⟨a,fr,tail,path⟩ := colon.run cur (k+4)
        obtain ⟨g,t,ge,kept,branch⟩ := moreTests_checked.runSegment a k
        rw [tail.head,table] at branch
        obtain ⟨j,u,lo,last,atEnd,rest⟩ := ih (afterSpaces bs)
          (show (afterSpaces bs).length < (58::bs).length by rw [List.length_cons]; omega)
          (tail.keep kept) (Separators.free bs) (gas := g) (by omega)
        rw [Separators.skip_spaces] at atEnd rest
        exact ⟨j,u,lo,fr.trans ((kept.weaken (by simp)).trans last),atEnd,path.trans (branch.trans rest)⟩
    · have eq : skip bs = bs := by
        cases bs with
        | nil => rfl
        | cons b bs =>
          simp only [List.headD_cons] at first sep
          simp [skip,first,sep]
      rw [eq,next,ite_eq_right sep]
      exact ⟨gas,s,by omega,Frame.refl,cur,rfl⟩

theorem run (cur : Cursor stop bs s) (rep : Block.Represents (located textpc%L.afterStatement s) m)
    (boundary : bs.headD 0 = 0 ∨ bs.headD 0 = 39 ∨ bs.headD 0 = 58)
    (enough : need + 10 * bs.length + 6 ≤ gas) :
    ∃ g t u, need ≤ g ∧ Frame s t Changes ∧ Cursor stop (skip bs) t ∧
      Block.Represents (located (done ((skip bs).headD 0)) t) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  have first : bs.headD 0 ≠ 32 := by rcases boundary with h|h|h <;> rw [h] <;> decide
  have eq : Test.select textpc%L.skipSeparator (CPU.widen (bs.headD 0)) check =
      next (bs.headD 0) := by rcases boundary with h|h|h <;> rw [h] <;> rfl
  obtain ⟨k,rfl⟩ := Interactive.Entry.splitGas gas 6
  obtain ⟨g,t,ge,fr,path⟩ := tests.runSegment s k
  rw [cur.head,eq] at path
  obtain ⟨j,v,lo,keep,atEnd,rest⟩ := loop (cur.keep fr) first (gas := g) (need := need) (by omega)
  have cut : region.cut (done ((skip bs).headD 0)) = true := by
    unfold done; split <;> decide +kernel
  obtain ⟨u,actual,upper,_,same⟩ := Block.reaches rep
    ((path.trans rest).trans (Block.exit cut j v))
  exact ⟨j,v,u,lo,(fr.weaken (by simp)).trans keep,atEnd,actual,upper,same⟩

end GWBasic.Proofs.Text.Statement.After
