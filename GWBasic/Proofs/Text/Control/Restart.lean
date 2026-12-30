import GWBasic.Proofs.Text.Control.Transfer
import GWBasic.Proofs.Interactive.Control.Jump

/-! On a self-jump the CPU skips the search. Strict ordering ensures
that the reused header is exactly the first record the source finds. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Spec.Environment} {pre post : List Row}
  {r : Row} {n gas : Nat} {s : CPU.State} {m : MachineState} {P : Invariant}

theorem Position.target (pos : Position w shadow pre (r::post)) (table : Table w shadow) :
    w.target r.number = some (r.source :: post.map Row.source) := by
  have ord := table.valid.order
  rw [pos.storage,Interactive.Entry.Store.Extended.Ordered,List.pairwise_map] at ord
  refine Interactive.Entry.Flow.self_target (w := w) (l := r.source) (post := post.map Row.source) (pre := pre.map Row.source) ?_ ?_
  · rw [Interactive.Entry.Store.Ordered,pos.source,List.pairwise_map]
    exact ord
  · rw [pos.source,List.map_append];rfl

namespace Restart

def region : Block.Region where
  cut pc := pc == textpc%L.restartLine || pc == textpc%L.seekTarget

noncomputable def exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

def destination (n current : Nat) : Int64 :=
  if n = current then textpc%L.restartLine else textpc%L.seekTarget

theorem compare (live : Live w env shadow textpc%L.seekLine s m)
    (mode : s.get .X24 = 1) (current : s.get .X12 = .ofNat 64 r.number)
    (bound : r.number ≤ 65529) (value : s.get .X17 = .ofNat 64 n) (small : n ≤ 65529) (gas : Nat) :
    ∃ t u, Frame s t [] ∧ Live w env shadow (destination n r.number) t u ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let a := compared s .X24 1
  let b := compared a .X17 (a.get .X12)
  have test : b.equal = true ↔ n = r.number := by
    unfold b a
    rw [compared_eq,get_compared,get_compared,value,current,beq_iff_eq,
      Interactive.Entry.Store.ofNat_eq (by omega) (by omega)]
  have fr : Frame s b [] := Frame.refl.cmp.cmp
  have path : exec (gas+4) textpc%L.seekLine s = exec gas (destination n r.number) b := by
    rw [more (textstep%L.seekLine _),more (textstep%L.seekLine_4 _),compared_eq,mode,
      ite_eq_right (by change ¬(!(1#64 == 1)) = true;decide),
      more (textstep%L.seekLine_8 _), BitVec.shiftLeft_zero,more (textstep%L.seekLine_12 _)]
    unfold destination
    split
    · rename_i eq;rw [ite_eq_left (test.mp eq)]
    · rename_i ne;rw [ite_eq_right (mt test.mpr ne)]
  have cut : region.cut (destination n r.number) = true := by unfold destination; split <;> decide +kernel
  obtain ⟨u,rep,upper,_,same⟩ := Block.reaches live.here.rep (path.trans (Block.exit cut gas b))
  exact ⟨b,u,fr,live.move fr rep upper,same⟩

end Restart

theorem storedJump {env : Runtime} (live : Live w env shadow textpc%L.seekLine s m)
    (pos : Position w shadow pre (r::post)) (base : s.get .X10 = .ofNat 64 (address pre))
    (mode : s.get .X24 = 1) (current : s.get .X12 = .ofNat 64 r.number)
    (column : s.get .X13 = .ofNat 64 env.column) (frames : Frames.Represents w shadow env.stack s)
    (number : s.get .X17 = .ofNat 64 n) (small : n ≤ 65529)
    (pending : Spec.Pending) (body : Spec.Code) (budget : 677100 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env (Spec.jump .terminal (env.state w pending)
      ⟨some r.number,body,post.map Row.source⟩ n)) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 4
  have bound := (live.recordAt pos).small
  obtain ⟨a,b,fr,here,step⟩ := Restart.compare live mode current bound number small k
  rw [step,Spec.jump]
  unfold Restart.destination at here
  by_cases eq : n = r.number
  · rw [ite_eq_left eq] at here
    rw [eq,pos.target live.saved.table]
    obtain ⟨g,t,u,ge,kept,line,path⟩ := Enter.restart here pos
      ((fr.reg _ (by decide)).trans base) ((fr.reg _ (by decide)).trans current)
      ((fr.reg _ (by decide)).trans mode) (need := 2) (gas := k) (by omega)
    rw [path]
    exact atLine line ((kept.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans column))
      ((frames.same fr.mem).same kept.mem) pending ge
  · rw [ite_eq_right eq] at here
    obtain ⟨pc,g,t,u,ge,kept,found,target,path⟩ := seekTarget here ((fr.reg _ (by decide)).trans number)
      small (need := 13779) (gas := k) (by omega)
    have saved := (fr.weaken (by simp)).trans kept
    rw [path]
    generalize w.target n = result at target ⊢
    cases target with
    | missing num =>
      exact signal_undefined.reportAt (d := .undefinedLine) (env.state w pending) (.inl (by decide)) found
        (.stored ((saved.reg _ (by decide)).trans mode) ((saved.reg _ (by decide)).trans current) bound)
        env.bound ((saved.reg _ (by decide)).trans column) (by omega)
    | found position addr val =>
      exact enter found position addr val ((saved.reg _ (by decide)).trans column)
        (frames.same saved.mem) pending ge

end GWBasic.Proofs.Text.Control
