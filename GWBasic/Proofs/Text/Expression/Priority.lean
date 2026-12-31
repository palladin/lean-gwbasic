import GWBasic.Proofs.Text.Expression.Tagged

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put)
open Kraken.AArch64 (MachineData)
open Statement (delimiter)
open Control.Path (exec more)
open Interactive.Entry hiding exec more

variable {pc dst : Int64} {s t : CPU.State} {d : MachineData} {last : Nat} {a n : Nat} {c : Char}
  {b : UInt8}

namespace Incoming

/-! Binding priorities are read from the expression stream. Every byte
outside the operator tests is a delimiter. -/

def priority (b : UInt8) : Word :=
  if b = 94 then 31 else if b = 238 then 37 else if b = 239 then 38
  else if b = 42 ∨ b = 47 then 32 else if b = 92 then 33 else if b = 243 then 34
  else if b = 43 ∨ b = 45 then 35 else if b = 60 ∨ b = 61 ∨ b = 62 then 36 else 39

def entry (b : UInt8) : Int64 :=
  if priority b = 39 then textpc%L.incoming_116 else textpc%L.priority

def Route (b : UInt8) (pc : Int64) (bound : Nat) : Prop :=
  ∀ s : CPU.State, s.get .X1 = CPU.widen b →
    ∃ t, Frame s t [.X0,.X5] ∧ (priority b ≠ 39 → t.get .X5 = priority b) ∧
      Path bound pc s (entry b) t

private theorem group {check : Int64} {cases : List Test.Case} {v : Word}
    (init : ∀ s : CPU.State, Block.atInstruction pc s = .ok (.internal,located check (s.put .X5 v)))
    (checks : Test.Checks exec .X1 dst check cases)
    (test : Test.select dst (CPU.widen b) cases = if priority b = v then textpc%L.priority else dst)
    (tag : v ≠ 39) (rest : priority b ≠ v → Route b dst n)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) : Route b pc (1 + cases.length*2 + n) := by
  intro s ch
  obtain ⟨t,fr,val,path⟩ := Path.tag (init s) checks ch plain
  rw [test] at path
  have keep : Frame s t [.X0,.X5] := fr.weaken (by decide)
  by_cases hit : priority b = v
  · rw [ite_eq_left hit] at path
    rw [entry,hit,ite_eq_right tag]
    exact ⟨t,keep,fun _ => val,path.extend (by omega)⟩
  rw [ite_eq_right hit] at path
  obtain ⟨z,fr',val',path'⟩ := rest hit t ((fr.reg _ (by decide)).trans ch)
  exact ⟨z,keep.trans fr',val',path.add path'⟩

verify_text L.incoming .. L.priority_4

private def test31 : List Test.Case := [⟨.eq,94,textpc%L.priority⟩]
private theorem select31 : ∀ b : UInt8,
    Test.select textpc%L.incoming_12 (CPU.widen b) test31 =
    if priority b = 31 then textpc%L.priority else textpc%L.incoming_12 := by decide +kernel
private theorem check31 : Test.Checks exec .X1 textpc%L.incoming_12 textpc%L.incoming_4 test31 :=
  by text_chain L.incoming_4 to L.incoming_12

private def test37 : List Test.Case := [⟨.eq,238,textpc%L.priority⟩]
private theorem select37 : ∀ b : UInt8,
    Test.select textpc%L.incoming_24 (CPU.widen b) test37 =
    if priority b = 37 then textpc%L.priority else textpc%L.incoming_24 := by decide +kernel
private theorem check37 : Test.Checks exec .X1 textpc%L.incoming_24 textpc%L.incoming_16 test37 :=
  by text_chain L.incoming_16 to L.incoming_24

private def test38 : List Test.Case := [⟨.eq,239,textpc%L.priority⟩]
private theorem select38 : ∀ b : UInt8,
    Test.select textpc%L.incoming_36 (CPU.widen b) test38 =
    if priority b = 38 then textpc%L.priority else textpc%L.incoming_36 := by decide +kernel
private theorem check38 : Test.Checks exec .X1 textpc%L.incoming_36 textpc%L.incoming_28 test38 :=
  by text_chain L.incoming_28 to L.incoming_36

private def test32 : List Test.Case := [⟨.eq,42,textpc%L.priority⟩,⟨.eq,47,textpc%L.priority⟩]
private theorem select32 : ∀ b : UInt8,
    Test.select textpc%L.incoming_56 (CPU.widen b) test32 =
    if priority b = 32 then textpc%L.priority else textpc%L.incoming_56 := by decide +kernel
private theorem check32 : Test.Checks exec .X1 textpc%L.incoming_56 textpc%L.incoming_40 test32 :=
  by text_chain L.incoming_40 to L.incoming_56

private def test33 : List Test.Case := [⟨.eq,92,textpc%L.priority⟩]
private theorem select33 : ∀ b : UInt8,
    Test.select textpc%L.incoming_68 (CPU.widen b) test33 =
    if priority b = 33 then textpc%L.priority else textpc%L.incoming_68 := by decide +kernel
private theorem check33 : Test.Checks exec .X1 textpc%L.incoming_68 textpc%L.incoming_60 test33 :=
  by text_chain L.incoming_60 to L.incoming_68

private def test34 : List Test.Case := [⟨.eq,243,textpc%L.priority⟩]
private theorem select34 : ∀ b : UInt8,
    Test.select textpc%L.incoming_80 (CPU.widen b) test34 =
    if priority b = 34 then textpc%L.priority else textpc%L.incoming_80 := by decide +kernel
private theorem check34 : Test.Checks exec .X1 textpc%L.incoming_80 textpc%L.incoming_72 test34 :=
  by text_chain L.incoming_72 to L.incoming_80

private def test35 : List Test.Case := [⟨.eq,43,textpc%L.priority⟩,⟨.eq,45,textpc%L.priority⟩]
private theorem select35 : ∀ b : UInt8,
    Test.select textpc%L.incoming_100 (CPU.widen b) test35 =
    if priority b = 35 then textpc%L.priority else textpc%L.incoming_100 := by decide +kernel
private theorem check35 : Test.Checks exec .X1 textpc%L.incoming_100 textpc%L.incoming_84 test35 :=
  by text_chain L.incoming_84 to L.incoming_100

private theorem relational (ne31 : priority b ≠ 31)
    (ne37 : priority b ≠ 37)
    (ne38 : priority b ≠ 38)
    (ne32 : priority b ≠ 32)
    (ne33 : priority b ≠ 33)
    (ne34 : priority b ≠ 34)
    (ne35 : priority b ≠ 35) :
    Route b textpc%L.incoming_100 4 := by
  intro s ch
  have tail : ∀ b : UInt8, priority b ∉ ([31,37,38,32,33,34,35] : List Word) →
      priority b = if b = 60 ∨ b = 61 ∨ b = 62 then 36 else 39 := by decide +kernel
  have eq := tail b (by simp; exact ⟨ne31,ne37,ne38,ne32,ne33,ne34,ne35⟩)
  let a := s.put .X5 36
  let d := a.put .X0 (a.get .X1 - 60)
  let t := compared d .X0 3
  have fr : Frame s t [.X0,.X5] := by unfold t d a;keep_registers
  have path := (((Path.step (textstep%L.incoming_100 s)).add
    (Path.step (textstep%L.incoming_104 a))).add (Path.step (textstep%L.incoming_108 d))).add
      (Path.step (textstep%L.incoming_112 t))
  have ok : (!t.ge) = true ↔ b = 60 ∨ b = 61 ∨ b = 62 := by
    unfold t d a
    simp only [compared_ge,get_put,ite_true,reduceCtorEq,ite_false,ch]
    exact (by decide +kernel : ∀ b : UInt8, (!decide (3 ≤ CPU.widen b - 60)) = true ↔
      b = 60 ∨ b = 61 ∨ b = 62) b
  rw [entry,eq]
  by_cases compare : b = 60 ∨ b = 61 ∨ b = 62
  · rw [ite_eq_left (ok.mpr compare)] at path
    rw [ite_eq_left compare,ite_eq_right (by decide : (36 : Word) ≠ 39)]
    exact ⟨t,fr,fun _ => by simp [t,d,a,get_compared,get_put],path⟩
  · rw [ite_eq_right (mt ok.mp compare)] at path
    rw [ite_eq_right compare,ite_eq_left rfl]
    exact ⟨t,fr,by simp,path⟩

theorem classify (b : UInt8) : Route b textpc%L.incoming 29 := by
  refine group (n := 26) (textstep%L.incoming) check31 (select31 b)
    (by decide) (fun ne31 => ?_)
  refine group (n := 23) (textstep%L.incoming_12) check37 (select37 b)
    (by decide) (fun ne37 => ?_)
  refine group (n := 20) (textstep%L.incoming_24) check38 (select38 b)
    (by decide) (fun ne38 => ?_)
  refine group (n := 15) (textstep%L.incoming_36) check32 (select32 b)
    (by decide) (fun ne32 => ?_)
  refine group (n := 12) (textstep%L.incoming_56) check33 (select33 b)
    (by decide) (fun ne33 => ?_)
  refine group (n := 9) (textstep%L.incoming_68) check34 (select34 b)
    (by decide) (fun ne34 => ?_)
  refine group (n := 4) (textstep%L.incoming_80) check35 (select35 b)
    (by decide) (fun ne35 => ?_)
  exact relational ne31 ne37 ne38 ne32 ne33 ne34 ne35

/-! Compare the pending and incoming operator priorities. The only
three outcomes are reduction, pushing a new operator and returning
to the enclosing unary expression. -/

def next (b : UInt8) (top : Word) : Int64 :=
  if priority b = 39 then
    if 39 ≤ top then textpc%L.popOperator else textpc%L.sumReduce
  else if top ≤ priority b then textpc%L.sumReduce else textpc%L.priority_8

private theorem delimiterPath {top : Word} (tag : s.get .X8 = top) :
    ∃ t, Frame s t [] ∧ Path 3 textpc%L.incoming_116 s
      (if 39 ≤ top then textpc%L.popOperator else textpc%L.sumReduce) t := by
  let c := compared s .X8 39
  have two := (Path.step (textstep%L.incoming_116 s)).add
    (Path.step (textstep%L.incoming_120 c))
  have eq : (!c.ge) = true ↔ ¬ 39 ≤ top := by
    simp only [c,compared_ge,tag,Bool.not_eq_true',decide_eq_false_iff_not]
  by_cases yes : 39 ≤ top
  · rw [ite_eq_right (not_not_intro yes ∘ eq.mp)] at two
    rw [ite_eq_left yes]
    exact ⟨c,Frame.refl.cmp,two.add (Path.step (textstep%L.incoming_124 c))⟩
  · rw [ite_eq_left (eq.mpr yes)] at two
    rw [ite_eq_right yes]
    exact ⟨c,Frame.refl.cmp,two.extend (by decide)⟩

private theorem comparePath {top : Word} (tag : s.get .X8 = top)
    (value : s.get .X5 = priority b) :
    ∃ t, Frame s t [] ∧ Path 3 textpc%L.priority s
      (if top ≤ priority b then textpc%L.sumReduce else textpc%L.priority_8) t := by
  let c := compared s .X5 (s.get .X8 <<< 0)
  have two := (Path.step (textstep%L.priority s)).add (Path.step (textstep%L.priority_4 c))
  simp only [c,compared_ge,BitVec.shiftLeft_zero,tag,value,decide_eq_true_eq] at two
  exact ⟨_,Frame.refl.cmp,two.extend (by decide)⟩

theorem decideNext {top : Word} (ch : s.get .X1 = CPU.widen b) (saved : s.get .X8 = top) :
    ∃ t, Frame s t [.X0,.X5] ∧ (priority b ≠ 39 → t.get .X5 = priority b) ∧
      Path 32 textpc%L.incoming s (next b top) t := by
  obtain ⟨a,fr,val,path⟩ := classify b s ch
  have tag := (fr.reg .X8 (by decide)).trans saved
  unfold entry at path
  unfold next
  by_cases delim : priority b = 39
  · rw [ite_eq_left delim] at path ⊢
    obtain ⟨t,keep,last⟩ := delimiterPath tag
    exact ⟨t,fr.trans (keep.weaken (by decide)),fun no => False.elim (no delim),path.add last⟩
  · rw [ite_eq_right delim] at path ⊢
    obtain ⟨t,keep,last⟩ := comparePath tag (val delim)
    exact ⟨t,fr.trans (keep.weaken (by decide)),fun _ =>
      (keep.reg _ (by decide)).trans (val delim),path.add last⟩

end Incoming
end GWBasic.Proofs.Text.Expression
