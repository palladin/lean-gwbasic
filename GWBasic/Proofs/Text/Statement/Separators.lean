import GWBasic.Proofs.Text.Statement.Cursor

/-! Before a statement, the colon loop skips spaces and empty
statements. An apostrophe ends the line without a dispatch. -/

namespace GWBasic.Proofs.Text.Statement

open Core AArch64 Interactive
open Interactive.Entry (located Frame leading afterSpaces leading_le splitGas)
open Kraken.AArch64 (MachineState)

def skip (bs : List UInt8) := bs.dropWhile fun b => b == 32 || b == 58

def handler (bs : List UInt8) : Handler :=
  let b := bs.headD 0
  if b = 0 ∨ b = 39 then .endLine else route b

namespace Separators

open Interactive.Entry

verify_text L.statement_4 .. L.statementSpace_20

def region : Block.Region where
  cut pc := pc == textpc%L.statement_28 || pc == textpc%L.endLine || pc == textpc%L.dispatchToken

noncomputable def exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

def choices : List Test.Case :=
  [⟨.eq,0,textpc%L.endLine⟩,⟨.eq,39,textpc%L.endLine⟩,⟨.ne,58,textpc%L.dispatchToken⟩]

theorem tests : Test.Checks exec .X1 textpc%L.statement_28 textpc%L.statement_4 choices := by
  text_chain L.statement_4 to L.statement_28

def next (b : UInt8) : Int64 :=
  if b = 58 then textpc%L.statement_28 else
    if b = 0 ∨ b = 39 then textpc%L.endLine else textpc%L.dispatchToken

theorem dispatch : ∀ b : UInt8,
    Test.select textpc%L.statement_28 (CPU.widen b) choices = next b := by decide +kernel

theorem cut (b : UInt8) : region.cut (next b) = true := by
  unfold next
  split <;> first | rfl | split <;> rfl

def spaces : Block.Region where
  cut pc := pc == textpc%L.statement

private theorem spaceStep {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (spaces.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    Block.exec spaces (gas+1) pc s = Block.exec spaces gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

theorem colon : Drop spaces textpc%L.statement_28 textpc%L.statement := by
  constructor
  · intro gas s; exact spaceStep (textstep%L.statement_28 s)
  · change SpaceLoop (Block.exec spaces) textpc%L.statementSpace textpc%L.statement
    space_steps spaceStep (textstep%L.statementSpace) (textstep%L.statementSpace_4)
      (textstep%L.statementSpace_8) (textstep%L.statementSpace_12)
      (textstep%L.statementSpace_16) (textstep%L.statementSpace_20)

variable {stop gas reserve : Nat} {s : CPU.State} {bs : List UInt8} {m : MachineState}

theorem examine (cur : Cursor stop bs s)
    (rep : Block.Represents (located textpc%L.statement s) m)
    (base : m.data.regs.X26 = 65536) (slot : Zero.Mapped m.data 65944) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [] ∧ Block.Represents (located (next (bs.headD 0)) t) u ∧
      Reset m.data u.data ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨v,start,h,first⟩ := scratch rep base slot (gas+6)
  obtain ⟨g,t,lo,fr,path⟩ := tests.runSegment s gas
  rw [cur.head, dispatch] at path
  unfold exec at path
  rw [Block.exit (cut _)] at path
  obtain ⟨u,actual,upper,_,eq⟩ := Block.reaches start path
  exact ⟨g,t,u,lo,fr,actual,h.after upper,first.trans eq⟩

theorem skip_spaces (bs : List UInt8) : skip (afterSpaces bs) = skip bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : b = 32
    · subst b; exact ih
    · rw [afterSpaces, List.dropWhile_cons_of_neg (p := (· == 32)) (mt beq_iff_eq.mp h)]

theorem free (bs : List UInt8) : (afterSpaces bs).headD 0 ≠ 32 := by
  have h := List.head?_dropWhile_not (· == (32 : UInt8)) bs
  unfold afterSpaces
  cases eq : bs.dropWhile (· == 32) with
  | nil => decide
  | cons b bs =>
    rw [eq] at h
    exact fun e => Bool.false_ne_true (h.symm.trans (beq_iff_eq.mpr e))

theorem loop (cur : Cursor stop bs s) (first : bs.headD 0 ≠ 32)
    (rep : Block.Represents (located textpc%L.statement s) m)
    (base : m.data.regs.X26 = 65536) (slot : Zero.Mapped m.data 65944)
    (budget : reserve + 122 + 12 * bs.length ≤ gas) :
    ∃ g t u, reserve ≤ g ∧ Frame s t Changes ∧ Cursor stop (skip bs) t ∧
      Block.Represents (located (handler (skip bs)).pc t) u ∧ Reset m.data u.data ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction bs using (measure (@List.length UInt8)).wf.induction generalizing s m gas with
  | h bs ih =>
    obtain ⟨k,rfl⟩ := splitGas gas 7
    obtain ⟨g,t,u,lo,fr,atNext,kept,path⟩ := examine cur rep base slot k
    have read := cur.keep fr
    have unchanged : Frame s t Changes := fr.weaken (by simp)
    by_cases sep : bs.headD 0 = 58
    · cases bs with
      | nil => exact False.elim ((by decide : (0 : UInt8) ≠ 58) sep)
      | cons b tail =>
        change b = 58 at sep
        subst b
        have len := length tail
        rw [List.length_cons] at budget
        obtain ⟨l,rfl⟩ := splitGas g (4 + leading tail * 6 + 1)
        rw [show l + (4 + leading tail * 6 + 1) = l + 4 + leading tail * 6 + 1 by omega] at path
        obtain ⟨v,w,frame,cursor,start,upper,drop⟩ := colon.reaches read atNext rfl l
        have saved := kept.after upper
        obtain ⟨gas,z,a,ge,rest,last,arrived,reset,run⟩ :=
          ih (afterSpaces tail) (by change (afterSpaces tail).length < tail.length + 1; omega)
            cursor (free _) start (saved.base.trans base) ⟨_,saved.empty⟩ (gas := l) (by omega)
        rw [skip_spaces] at last arrived
        exact ⟨gas,z,a,ge,(unchanged.trans frame).trans rest,last,arrived,saved.trans reset,
          path.trans (drop.trans run)⟩
    · have stayed : skip bs = bs := by
        cases bs with
        | nil => rfl
        | cons b bs =>
          change b ≠ 32 at first
          change b ≠ 58 at sep
          simp [skip, first, sep]
      rw [stayed]
      rw [next, ite_eq_right sep] at atNext
      unfold handler
      dsimp only
      split
      · rename_i finish
        rw [ite_eq_left finish] at atNext
        exact ⟨g,t,u,by omega,unchanged,read,atNext,kept,path⟩
      · rename_i more
        rw [ite_eq_right more] at atNext
        obtain ⟨left,rfl⟩ := splitGas g 115
        obtain ⟨j,v,w,ge,stable,actual,upper,last⟩ := select atNext read.head left
        exact ⟨j,v,w,by omega,unchanged.trans (stable.weaken (by simp)),read.keep stable,actual,
          kept.after upper,path.trans last⟩

end Separators

end GWBasic.Proofs.Text.Statement
