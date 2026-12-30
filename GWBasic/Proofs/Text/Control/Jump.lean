import GWBasic.Proofs.Text.Control.Search

/-! Resolve the line-number comparison after findLine and follow the
branch to either enterRecord or undefinedLine. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended
open Interactive.Entry (Frame located get_put compared splitGas)
open Kraken.AArch64 (MachineState XReg)

variable {w packed : Spec.Workspace} {env : Spec.Environment} {pc : Int64}
  {s t : CPU.State} {m u : MachineState} {n gas need : Nat}

inductive Target (w packed : Spec.Workspace) (n : Nat) (s : CPU.State) :
    Option (List Spec.Line) → Int64 → Prop where
  | missing (value : s.get .X7 = .ofNat 64 n) :
      Target w packed n s none textpc%L.undefinedLine
  | found {pre r post} (position : Position w packed pre (r::post))
      (pos : s.get .X10 = .ofNat 64 (address pre)) (number : s.get .X5 = .ofNat 64 r.number) :
      Target w packed n s (some (r.source :: post.map Row.source)) textpc%L.enterRecord

namespace Compare

def region : Block.Region where
  cut pc := pc == textpc%L.enterRecord || pc == textpc%L.undefinedLine

noncomputable def exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

theorem run (s : CPU.State) (gas : Nat) :
    let t := compared s .X7 (s.get .X5)
    exec (gas+3) textpc%L.seekTarget_8 s =
      if t.equal then Block.stop gas (located textpc%L.enterRecord t)
      else Block.stop (gas+1) (located textpc%L.undefinedLine t) := by
  dsimp only
  rw [more (textstep%L.seekTarget_8 s),BitVec.shiftLeft_zero,more (textstep%L.seekTarget_12 _)]
  cases eq : (compared s .X7 (s.get .X5)).equal
  · exact Block.exit (region := region) (pc := textpc%L.undefinedLine) (by decide +kernel) _ _
  · exact (more (textstep%L.seekTarget_16 _)).trans
      (Block.exit (region := region) (pc := textpc%L.enterRecord) (by decide +kernel) _ _)

end Compare

theorem seekTarget (live : Live w env packed textpc%L.seekTarget s m)
    (value : s.get .X17 = .ofNat 64 n) (small : n ≤ 65529) (budget : need+663317 ≤ gas) :
    ∃ pc g t u, need ≤ g ∧ Frame s t seekRegs ∧ Live w env packed pc t u ∧
      Target w packed n t (w.target n) pc ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨g,t,u,ge,fr,current,num,addr,found,path⟩ := seek live value small
    (need := need+3) (gas := gas) (by rw [Nat.add_assoc]; exact budget)
  obtain ⟨k,rfl⟩ := splitGas g 3
  obtain ⟨pre,post,position,left,right,src,limit⟩ := lookup live.saved.table n small
  rw [left] at addr
  rw [right] at found
  let v := compared t .X7 (t.get .X5)
  have last : Frame t v [] := Frame.refl.cmp
  have test : v.equal = true ↔ first (post.map Row.encoded) = n := by
    change (t.get .X7 == t.get .X5) = true ↔ _
    rw [beq_iff_eq,num,found,ofNat_eq (by omega) (by omega),eq_comm]
  have branch := Compare.run t k
  dsimp only at branch
  rw [src]
  by_cases hit : first (post.map Row.encoded) = n
  · rw [ite_eq_left hit]
    rw [ite_eq_left (test.mpr hit)] at branch
    obtain ⟨z,rep,upper,_,step⟩ := Block.reaches (region := Compare.region) current.here.rep branch
    refine ⟨_,k,v,z,by omega,fr.trans (last.weaken (by simp)),current.move last rep upper,?_,path.trans step⟩
    cases post with
    | nil => change 65535 = n at hit; omega
    | cons r rs => exact .found position addr found
  · rw [ite_eq_right hit]
    rw [ite_eq_right (mt test.mp hit)] at branch
    obtain ⟨z,rep,upper,_,step⟩ := Block.reaches (region := Compare.region) current.here.rep branch
    exact ⟨_,k+1,v,z,by omega,fr.trans (last.weaken (by simp)),current.move last rep upper,
      .missing num,path.trans step⟩

theorem seekDirect (live : Live w env packed textpc%L.seekLine s m)
    (mode : s.get .X24 = 0) (gas : Nat) :
    ∃ t u, Frame s t [] ∧ Live w env packed textpc%L.seekTarget t u ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,cmp,first,k1⟩ := Block.single live.here.rep
    (by change (textpc%L.seekLine : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.seekLine s)
  let t := compared s .X24 1
  have cond : t.equal = false := by simp [t,compared,mode]
  have step := textstep%L.seekLine_4 t
  rw [cond,ite_eq_left (by decide)] at step
  obtain ⟨u,jump,here,k2⟩ := Block.single first
    (by change (textpc%L.seekLine_4 : Int64) ≠ ImageIndex.pollPC; decide +kernel) step
  have fr : Frame s t [] := Frame.refl.cmp
  exact ⟨t,u,fr,live.move fr here (k1.trans k2),
    (Statement.internal_cycle cmp (gas+1)).trans (Statement.internal_cycle jump gas)⟩

end GWBasic.Proofs.Text.Control
