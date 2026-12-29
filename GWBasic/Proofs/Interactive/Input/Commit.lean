import GWBasic.Proofs.Interactive.Input.Write

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value Variable)
open Packed

variable {s : Spec.State} {m : CPU.State} {gas stop budget : Nat} {xs ys tail : Code}
  {names : List Variable} {endAt : Nat} {req : Spec.Request} {zs : Code}
  {pairs : List (Variable × Value)}

private theorem resume (ctx : Status s (atNames req xs) stop m) (buf : Buffer stop xs m)
    (ptr : m.get .X3 = .ofNat 64 (address stop xs)) (edge : Boundary xs req.resume.body)
    (lo : 66006 ≤ gas) :
    Sim (Spec.advance .terminal s req.resume) (exec gas pc%L.inputDone m) := by
  obtain ⟨j,rfl⟩ : ∃ j, gas = j+1+3+2 := ⟨gas-6,by omega⟩
  let a := (m.put .X4 (m.get .X3)).put .X30 pc%L.inputDone_8
  have fa : Frame m a [.X4,.X30] := (Frame.refl.put (by decide)).put (by decide)
  obtain ⟨t,run,ft,cur⟩ := readToken (buf.keep fa.mem) (by simp [a,get_put,ptr]) (j+1)
  rw [show CPU.returnPC a .X30 = pc%L.inputDone_8 by simp [CPU.returnPC,a,get_put]; rfl] at run
  execute_pc L.inputDone .. L.inputDone_4
  rw [run,more (step%L.inputDone_8 _)]
  have h := (ctx.keep fa).keep ft
  exact afterStatement h.active h.place (Expression.reachAfter h.source edge) cur edge (by omega)

private theorem complete (edge : Boundary xs req.resume.body) (base : 1160000 ≤ budget) :
    Continue req stop endAt budget xs [] [] := by
  intro s m gas ctx buf ptr cur mode lo
  obtain ⟨j,rfl⟩ := splitGas gas 6
  obtain ⟨a,step,fr⟩ := lastField buf ptr cur edge j
  rw [step,ite_eq_left rfl]
  obtain ⟨k,rfl⟩ := splitGas j 3
  execute_pc L.lastField_8 .. L.lastField_16
  have eq := (fr.reg .X6 (by decide)).trans mode
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,eq,beq_self_eq_true]
  let b := compared (a.put .X0 63996) .X6 63996
  have f : Frame m b [.X0,.X27] := (fr.put (by decide)).cmp
  rw [Spec.receive.commit]
  exact resume (ctx.keep f) (buf.keep f.mem) ((f.reg _ (by decide)).trans ptr) edge (by omega)

private theorem positive (parsed : Names xs tail names) : 0 < weight xs := by
  cases xs with
  | nil => obtain ⟨n,e⟩ := parsed.parse; cases n <;> contradiction
  | cons x xs =>
    have := Expression.token_pos x
    simp only [weight,List.map_cons,List.sum_cons]; omega

/-- Only validated rows enter this pass. The induction hypothesis is
applied to the new workspace, so e.g. INPUT A,A overwrites A twice. -/
theorem commitRow (atPair : PairAt stop endAt xs ys m) (src : Reach xs)
    (parsed : Names xs req.resume.body names) (mode : m.get .X6 = 63996)
    (act : Active s req.resume.line m)
    (place : Place s.work m stop req.resume.line req.resume.following)
    (valid : Spec.fields names ys = some pairs) (lo : 1160000+allowance xs ys ≤ gas) :
    Sim (Spec.receive.commit .terminal req s pairs) (exec gas pc%L.inputField m) := by
  induction names generalizing xs ys gas m s pairs with
  | nil => exact False.elim (parsed.nonempty rfl)
  | cons x names ih =>
    have wt := positive parsed
    unfold allowance at lo
    obtain ⟨a,ds,i,kind,rest,fr,buf,shape,lt,eq,r,dest,ptr,read⟩ :=
      pair atPair src parsed (.inr mode)
        (by omega : 1160000+1420*(weight xs-1)+900+6*size xs+cost ys+520 ≤ gas)
    cases eq
    cases read with
    | bad _ _ _ fail =>
      rw [invalid fail rfl] at valid
      contradiction
    | @done g b value zs left step fb ok cur out =>
      have f := fr.trans (fb.weaken (by decide))
      have ctx : Status s (atNames req ds) stop b :=
        ⟨act.keep f,place.keep (f.reg _ (by decide)) rfl,shape⟩
      let budget := 1160000+1420*(weight xs-1)+400+6*size ds+cost zs
      have base : 1160000 ≤ budget := by unfold budget; omega
      have writeNext (ps : List (Variable × Value)) := write (pairs := ps) (input := value) (budget := budget) ctx (buf.keep fb.mem)
        ((fb.reg _ (by decide)).trans ptr) cur ((f.reg _ (by decide)).trans mode)
        ((fb.reg _ (by decide)).trans dest) out (gas := g)
      rw [step]
      cases r with
      | last edge =>
        rw [lastSpec ok] at valid
        split at valid
        · rename_i h; subst zs; cases valid
          exact writeNext [] (complete edge base) base (by unfold budget; omega)
        contradiction
      | @more ds _ h =>
        by_cases sep : ∃ tail, zs = .char ',' :: tail
        · obtain ⟨tail,rfl⟩ := sep
          rw [moreSpec ok h.nonempty] at valid
          obtain ⟨after,rest,rfl⟩ := Option.map_eq_some_iff.mp valid
          refine writeNext after ?_ base (by unfold budget; omega)
          intro st u fuel status prog pos data check plenty
          unfold budget at plenty
          obtain ⟨k,rfl⟩ := splitGas fuel 9
          obtain ⟨w,run,fw,next⟩ := commas prog pos data k
          have lower := weight_le (List.suffix_cons (.char ',') ds)
          have smaller := size_le (List.suffix_cons (.char ',') ds)
          have cheap : cost tail ≤ cost (.char ',' :: tail) :=
            Nat.mul_le_mul_left _ (size_le (List.suffix_cons _ _))
          rw [run]
          have after := status.keep fw
          exact ih next shape.tail h ((fw.reg _ (by decide)).trans check)
            after.active after.place rest (by unfold allowance; omega)
        rw [missing ok h.nonempty sep] at valid
        contradiction

end GWBasic.Proofs.Interactive.Entry.Flow.Input
