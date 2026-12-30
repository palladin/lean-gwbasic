import GWBasic.Proofs.Text.Listing.Gate
import GWBasic.Proofs.Text.Control.Search
import GWBasic.Proofs.Text.Control.LineStart

/-! Explicit EDIT and stored syntax errors share this exact search.
A missing number also becomes the current line, even with no record. -/

namespace GWBasic.Proofs.Text.Control.Listing

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended (start first before after records)
open Interactive.Entry (Frame located get_put compared splitGas)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Spec.Environment} {pc pc' : Int64}
  {s t : CPU.State} {m u : MachineState} {n gas : Nat} {pre post : List Row} {r : Row} {P : Invariant}


open Interactive.Entry.Store.Extended (findRegs)
open Interactive.Entry (Scratch get_compared)

private theorem compare (live : Live w env shadow textpc%L.editLine_12 s m) (gas : Nat) :
    let v := compared s .X7 (s.get .X5)
    ∃ b, Live w env shadow (if v.equal then textpc%L.editLine_20 else textpc%L.undefinedLine) v b ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  dsimp only
  let v := compared s .X7 (s.get .X5)
  obtain ⟨a,step,next,first⟩ := Block.single live.here.rep
    (by change (textpc%L.editLine_12 : Int64) ≠ ImageIndex.pollPC;decide +kernel)
    (textstep%L.editLine_12 s)
  rw [BitVec.shiftLeft_zero] at next
  obtain ⟨b,branch,rep,last⟩ := Block.single next
    (by change (textpc%L.editLine_16 : Int64) ≠ ImageIndex.pollPC;decide +kernel)
    (textstep%L.editLine_16 v)
  rw [Interactive.Entry.Display.swap] at rep
  have fr : Frame s v [] := Frame.refl.cmp
  exact ⟨b,live.move fr rep (first.trans last),
    (Statement.internal_cycle step _).trans (Statement.internal_cycle branch _)⟩

theorem edit {col : Nat} (live : Live w env shadow textpc%L.editLine s m)
    (value : s.get .X7 = .ofNat 64 n) (small : n ≤ 65529) (bound : col ≤ 80) (column : s.get .X13 = .ofNat 64 col)
    (budget : 1153343 ≤ gas) (error : Cycle Spec.Session.Context)
    (missing : w.target n = none →
      ∀ t u g, Live {w with current := n} env {shadow with current := n} textpc%L.undefinedLine t u →
        t.get .X24 = s.get .X24 → t.get .X12 = s.get .X12 → t.get .X13 = 0 → 211 ≤ g →
        Matches (Related P) error (Console.cycle .terminal g (.running none u))) :
    Matches (Related P) (output (Interactive.Entry.Display.margin col) (((w.target n).bind List.head?).elim error (fun l =>
      Spec.Session.lift env (Spec.prefill w l)))) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 14
  let a := s.put .X9 (s.get .X7)
  have f : Frame s a [.X9] := Frame.refl.put (by decide)
  obtain ⟨b,step,rep,high⟩ := Block.single live.here.rep
    (by change (textpc%L.editLine : Int64) ≠ ImageIndex.pollPC;decide +kernel)
    (textstep%L.editLine s)
  have begun := live.current small (Scratch.frame f) (by simp [a,get_put,value]) rep high
  obtain ⟨j,y,c,le,fy,here,zero,firstStep⟩ := begun.startLine (dst:=textpc%L.editLine_8)
    (textstep%L.editLine_4 a) bound ((f.reg _ (by decide)).trans column) (i+1)
  obtain ⟨k,rfl⟩ := splitGas j 1
  let z := y.put .X30 textpc%L.editLine_12
  have fz : Frame y z [.X30] := Frame.refl.put (by decide)
  obtain ⟨d,call,rp,saved⟩ := Block.single here.here.rep
    (by change (textpc%L.editLine_8 : Int64) ≠ ImageIndex.pollPC;decide +kernel)
    (textstep%L.editLine_8 y)
  have start := here.move fz rp saved
  have fr : Frame s z [.X0,.X9,.X13,.X28,.X30] :=
    ((f.weaken (by decide)).trans (fy.weaken (by decide))).trans (fz.weaken (by decide))
  have link : CPU.returnPC z .X30 = textpc%L.editLine_12 := by
    rw [CPU.returnPC];unfold z;rw [get_put,ite_eq_left rfl];rfl
  rw [Statement.internal_cycle step (i+13),firstStep]
  apply Interactive.Entry.output_match
  rw [Statement.internal_cycle call k]
  obtain ⟨g,t,u,ge,keep,here,idx,num,path⟩ := search start link (by decide +kernel)
    ((fr.reg _ (by decide)).trans value) (by omega) (gas := k) (need := 490017) (by omega)
  obtain ⟨j,rfl⟩ := splitGas g 2
  obtain ⟨pre,post,pos,left,right,src,limit⟩ := lookup live.saved.table n small
  change t.get .X10 = .ofNat 64 (Interactive.Entry.Store.Extended.start (before shadow.lines n)) at idx
  change t.get .X5 = .ofNat 64 (first (after shadow.lines n)) at num
  rw [left] at idx
  rw [right] at num
  let v := compared t .X7 (t.get .X5)
  have last : Frame t v [] := Frame.refl.cmp
  have reg := (keep.reg .X7 (by decide)).trans ((fr.reg _ (by decide)).trans value)
  have test : v.equal = true ↔ first (post.map Row.encoded) = n := by
    change (t.get .X7 == t.get .X5) = true ↔ _
    rw [beq_iff_eq,reg,num,Interactive.Entry.Store.ofNat_eq (by omega) (by omega),eq_comm]
  obtain ⟨b,done,same⟩ := compare here j
  rw [path,same]
  by_cases hit : first (post.map Row.encoded) = n
  · rw [ite_eq_left (test.mpr hit)] at done
    rw [src,ite_eq_left hit]
    cases post with
    | nil => change 65535 = n at hit;omega
    | cons r rs =>
      change r.number = n at hit
      subst n
      exact found (w := {w with current := r.number}) done (pos.current r.number) ((last.reg _ (by decide)).trans idx)
        ((last.reg _ (by decide)).trans num) ((last.reg _ (by decide)).trans reg) (by omega)
  · rw [ite_eq_right (mt test.mp hit)] at done
    rw [ite_eq_right hit] at src
    rw [src]
    exact missing src v b j done
      ((keep.reg _ (by decide)).trans (fr.reg _ (by decide)))
      ((keep.reg _ (by decide)).trans (fr.reg _ (by decide)))
      ((keep.reg _ (by decide)).trans ((fz.reg _ (by decide)).trans zero)) (by omega)


end GWBasic.Proofs.Text.Control.Listing
