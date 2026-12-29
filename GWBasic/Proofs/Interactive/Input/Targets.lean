import GWBasic.Proofs.Interactive.Input.Variable

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code spaces targets)
open Expression
open Expression.Scalar (letter noName)

variable {m : CPU.State} {gas stop budget : Nat} {xs ys : Code}

verify_pc L.checkTarget .. L.checkTarget_40

private def tests : List Test.Case :=
  [⟨.eq,0,pc%L.emitPrompt⟩,⟨.eq,58,pc%L.emitPrompt⟩,⟨.eq,39,pc%L.emitPrompt⟩,⟨.ne,44,pc%L.syntax⟩]

private theorem chain : Test.Chain .X1 pc%L.checkTarget_36 pc%L.checkTarget_4 tests := by
  test_chain L.checkTarget_4 to L.checkTarget_36

private theorem targetPC : ∀ b : UInt8, Test.select pc%L.checkTarget_36 (CPU.widen b) tests =
    if b = 0 ∨ b = 39 ∨ b = 58 then pc%L.emitPrompt else
    if b = 44 then pc%L.checkTarget_36 else pc%L.syntax := by decide +kernel

abbrev targetRegs : List XReg := .X30 :: Scalar.regs

private def dest (n : Nat) (xs : Code) : Int64 :=
  if (targets.loop n (splitArgs xs).1).isSome then pc%L.emitPrompt else pc%L.syntax

private theorem invalid (cur : Cursor stop xs m) (src : Reach xs) (bad : ¬letter (head xs))
    (n gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) pc%L.checkTarget m =
      exec g (dest n xs) t ∧ Frame m t targetRegs := by
  have link : Frame m (m.put .X30 pc%L.checkTarget_4) [.X30] := Frame.refl.put (by decide)
  obtain ⟨g,t,left,run,fr⟩ := Scalar.validate (cur.keep link) gas
  rw [ite_eq_right bad] at run
  have d : dest n xs = pc%L.syntax := by
    cases n with
    | zero => rfl
    | succ n => rw [dest,targets.loop,noName cur src bad]; rfl
  rw [d,more (step%L.checkTarget _)]
  exact ⟨g,t,left,run,(link.weaken (by decide)).trans (fr.weaken (by decide))⟩

private theorem finalTarget {name : Spec.Variable}
    (read : Spec.variable? (splitArgs xs).1 = some (name,(splitArgs ys).1))
    (endArgs : (splitArgs ys).1 = []) (n : Nat) :
    dest (n+1) xs = pc%L.emitPrompt := by
  rw [dest,targets.loop,read,endArgs]; rfl

private theorem commaTarget {name : Spec.Variable}
    (read : Spec.variable? (splitArgs xs).1 = some (name,(splitArgs (.char ',' :: ys)).1))
    (n : Nat) : dest (n+1) xs = dest n (spaces ys) := by
  rw [dest,dest,targets.loop,read,split_cons _ (by decide) (by decide) (by decide),split_spaces]
  cases eq : targets.loop n (spaces (splitArgs ys).1) <;> simp [eq]

private theorem wrongTarget {name : Spec.Variable}
    (read : Spec.variable? (splitArgs xs).1 = some (name,(splitArgs ys).1))
    (more : (splitArgs ys).1 ≠ []) (no : ¬∃ tail, (splitArgs ys).1 = .char ',' :: tail)
    (n : Nat) : dest (n+1) xs = pc%L.syntax := by
  rw [dest,targets.loop,read]
  generalize (splitArgs ys).1 = args at *
  cases args with
  | nil => contradiction
  | cons x tail =>
    have ne : x ≠ .char ',' := by intro eq; exact no ⟨tail,by rw [eq]⟩
    simp [ne]

/-- Each iteration consumes a variable and, if present, a comma.
One pass checks the entire list before any prompt byte is written. -/
private theorem check (cur : Cursor stop xs m) (src : Reach xs) (n : Nat)
    (len : (splitArgs xs).1.length ≤ n)
    (lo : budget + 5 + 44*n + 6*size xs ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.checkTarget m = exec g (dest n xs) t ∧
      Frame m t targetRegs := by
  induction n generalizing xs m gas with
  | zero =>
    have empty : (splitArgs xs).1 = [] := List.length_eq_zero_iff.mp (by omega)
    have bad : ¬letter (head xs) := by
      rw [split_empty cur.ok] at empty
      rcases empty with eq | eq | eq <;> rw [eq] <;> decide
    obtain ⟨k,rfl⟩ := splitGas gas 5
    obtain ⟨g,t,left,run,fr⟩ := invalid cur src bad 0 k
    exact ⟨g,t,by omega,run,fr⟩
  | succ n ih =>
    by_cases valid : letter (head xs)
    · obtain ⟨k,rfl⟩ := splitGas gas 1
      obtain ⟨g,a,ys,name,left,run,fr,after,read,used,shape⟩ :=
        variableCall cur src valid pc%L.checkTarget_4
          (by omega : (budget+24+44*n)+6*size xs+24 ≤ k)
      obtain ⟨l,rfl⟩ := splitGas g 8
      obtain ⟨u,t,spare,test,ft,next⟩ := after.tests chain l
      rw [targetPC] at test
      simp only [← split_empty after.ok] at test
      have call : exec k pc%L.scalar (m.put .X30 pc%L.checkTarget_4) = _ := run
      have step : exec (l+8) pc%L.checkTarget_4 a = _ := test
      rw [more (step%L.checkTarget _),call,step]
      have keep := fr.trans (ft.weaken (by decide))
      by_cases last : (splitArgs ys).1 = []
      · rw [ite_eq_left last,finalTarget read last]
        exact ⟨u,t,by omega,rfl,keep⟩
      rw [ite_eq_right last]
      have comma : head ys = 44 ↔ ∃ tail, ys = .char ',' :: tail :=
        head_char (b := 44) next.ok (by decide) (by decide)
      by_cases sep : head ys = 44
      · rw [ite_eq_left sep]
        obtain ⟨tail,rfl⟩ := comma.mp sep
        obtain ⟨v,rfl⟩ := splitGas u 1
        obtain ⟨j,b,fuel,skip,fb,rest⟩ := afterComma next pc%L.checkTarget_40
          (by omega : (budget+6+44*n)+6*size (.char ',' :: tail)+6 ≤ v)
        obtain ⟨w,rfl⟩ := splitGas j 1
        have lt := (Consumed.one (.char ',') tail).spaces.shorter
        have := used.shorter
        obtain ⟨z,c,low,go,fc⟩ := ih rest shape.tail.spaces (by omega) (gas := w) (by omega)
        have readComma : exec v pc%L.nextChar (t.put .X30 pc%L.checkTarget_40) = _ := skip
        rw [commaTarget read,more (step%L.checkTarget_36 _),readComma,more (step%L.checkTarget_40 _)]
        exact ⟨z,c,low,go,(keep.trans (fb.weaken (by decide))).trans fc⟩
      rw [ite_eq_right sep,wrongTarget read last (mt (splitChar ys (by decide) (by decide)).mp (mt comma.mpr sep))]
      exact ⟨u,t,by omega,rfl,keep⟩
    obtain ⟨k,rfl⟩ := splitGas gas 5
    obtain ⟨g,t,left,run,fr⟩ := invalid cur src valid (n+1) k
    exact ⟨g,t,by omega,run,fr⟩

theorem validate (cur : Cursor stop xs m) (src : Reach xs) (lo : budget+25100 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.checkTarget m =
      exec g (if (Spec.targets (splitArgs xs).1).isSome then pc%L.emitPrompt else pc%L.syntax) t ∧
      Frame m t targetRegs := by
  have len : (splitArgs xs).1.length ≤ xs.length := by
    suffices ∀ (q : Bool) (ts : Code), (Spec.Parser.splitStatement.split false q ts).1.length ≤ ts.length from
      this false xs
    intro q ts
    induction ts generalizing q with
    | nil => exact Nat.le_refl _
    | cons x ts ih =>
      rw [Spec.Parser.splitStatement.split]
      split
      · exact Nat.zero_le _
      split
      · exact Nat.zero_le _
      exact Nat.succ_le_succ (ih _)
  have := Nat.le_trans (length_le_weight _) src.bound
  have sizeBound := cur.bound
  change xs.length ≤ 255 at this
  exact check cur src _ (Nat.le_refl _) (by omega : budget+5+44*(splitArgs xs).1.length+6*size xs ≤ gas)

end GWBasic.Proofs.Interactive.Entry.Flow.Input
