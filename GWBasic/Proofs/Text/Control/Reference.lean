import GWBasic.Proofs.Text.Control.Digit

/-! Read a reference out of a packed statement. The result is expressed
in terms of lineNumber on the independent source token list. -/

namespace GWBasic.Proofs.Text.Control.Reference

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put leading afterSpaces splitGas)
open Interactive.Entry.Flow (packed head size digitValue splitArgs numberFrom reference)
open Interactive.Entry.Reader (digit)
open Statement (Cursor)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (XReg MachineState)

variable {s : CPU.State} {stop n gas need : Nat} {xs : Code}

/-- A line reference can only cross spaces and digits. This leaves every
possible return delimiter available for the subroutine scanner. -/
inductive Skipped : Code → Code → Prop where
  | refl {xs : Code} : Skipped xs xs
  | step {xs ys : Code} {c : Char} (ok : c = ' ' ∨ (48 ≤ c.toNat ∧ c.toNat < 58)) (next : Skipped xs ys) :
      Skipped (.char c::xs) ys

theorem Skipped.suffix {ys} (a : Skipped xs ys) : List.IsSuffix ys xs := by
  induction a with
  | refl => exact ⟨[],rfl⟩
  | step _ _ ih => exact ih.trans (List.suffix_cons _ _)

theorem Skipped.blanks (xs : Code) : Skipped xs (spaces xs) := by
  induction xs with
  | nil => exact .refl
  | cons x xs ih =>
    rw [spaces,List.dropWhile_cons]
    split
    · rename_i h
      rw [beq_iff_eq.mp h]
      exact .step (.inl rfl) ih
    · exact .refl

theorem Skipped.consume (a : Tokens xs) (d : digit (head xs)) {ys}
    (after : Skipped (spaces xs.tail) ys) : Skipped xs ys := by
  obtain ⟨c,zs,rfl,_⟩ := a.number d
  change digit c.toNat.toUInt8 at d
  unfold digit at d
  rw [Interactive.Entry.Store.Extended.printable_byte (a.ok c (by simp))] at d
  refine .step (.inr d) ?_
  have trans {x y z : Code} (h : Skipped x y) (k : Skipped y z) : Skipped x z := by
    induction h with
    | refl => exact k
    | step ok _ ih => exact .step ok (ih k)
  exact trans (.blanks zs) after

theorem nextNumber (a : Tokens xs) (n : Nat) :
    numberFrom n (unpack xs) =
      if n < 6553 ∧ digit (head (spaces xs)) then
        numberFrom (10*n+digitValue (spaces xs)) (unpack (spaces xs).tail)
      else (n,(splitArgs (unpack (spaces xs))).1) := by
  rw [Interactive.Entry.Flow.numberFrom_step _ a.ascii,a.source]
  simp only [a.rest.digit_iff]
  split
  · rename_i yes
    obtain ⟨c,ys,eq,src,val⟩ := a.rest.number yes.2
    rw [val,src,eq];rfl
  · rfl

theorem start (a : Tokens xs) (d : digit (head xs)) :
    reference (unpack xs) = some (numberFrom (digitValue xs) (unpack xs.tail)) := by
  rw [Interactive.Entry.Flow.reference_start a.ascii (a.digit_iff.mpr d)]
  obtain ⟨c,ys,eq,src,val⟩ := a.number d
  rw [val,src,eq];rfl

theorem loop (a : Tokens xs) (cur : Cursor stop (packed xs) s) (d : digit (head xs))
    (small : n < 6553) (ten : s.get .X0 = 10) (value : s.get .X17 = .ofNat 64 n) (limit : s.get .X20 = 6553)
    (budget : need+1+13*size xs ≤ gas) :
    ∃ g t ys v, need ≤ g ∧ exec gas textpc%L.lineDigit s = exec g (CPU.returnPC s .X30) t ∧
      Frame s t lineRegs ∧ Cursor stop (packed ys) t ∧ v ≤ 65529 ∧ t.get .X17 = .ofNat 64 v ∧
      numberFrom (10*n+digitValue xs) (unpack xs.tail) = (v,(splitArgs (unpack ys)).1) ∧
      Skipped xs ys := by
  induction xs using (measure size).wf.induction generalizing n gas s with
  | h xs ih =>
    have len : size xs = 1 + size xs.tail := by
      obtain ⟨c,tail,rfl,_⟩ := a.number d
      exact Interactive.Entry.Flow.size_cons _ _
    have rest := a.sub (List.tail_suffix xs).subset
    have away := rest.length
    let num := 10*n+digitValue xs
    have bound : num ≤ 65529 := by unfold num digitValue; unfold digit at d; omega
    obtain ⟨k,rfl⟩ : ∃ k, gas = k+5+4+leading (packed xs.tail)*6+4 :=
      ⟨gas-(13+leading (packed xs.tail)*6),by omega⟩
    obtain ⟨u,read,fr,next,val⟩ := consume a cur d small ten value (k+5)
    obtain ⟨g,b,lo,test,fr'⟩ := decideNext next bound val ((fr.reg _ (by decide)).trans limit) k
    have frame := fr.trans (fr'.weaken (by decide))
    have current := keep next fr'
    rw [read,test,nextNumber rest]
    by_cases yes : num < 6553 ∧ digit (head (spaces xs.tail))
    · rw [ite_eq_left yes,ite_eq_left yes]
      obtain ⟨j,t,ys,v,left,run,saved,last,le,found,result,after⟩ := ih (spaces xs.tail)
        (show size (spaces xs.tail) < size xs by omega) rest.rest current yes.2 yes.1
        ((frame.reg _ (by decide)).trans ten) ((fr'.reg _ (by decide)).trans val)
        ((frame.reg _ (by decide)).trans limit) (gas := g) (by omega)
      rw [frame.ret] at run
      exact ⟨j,t,ys,v,left,run,frame.trans saved,last,le,found,result,Skipped.consume a d after⟩
    · obtain ⟨j,rfl⟩ := splitGas g 1
      rw [ite_eq_right yes,ite_eq_right yes,more (textstep%Interactive.Entry.Extended.Reader.L.lineNumberEnd _),
        frame.ret]
      exact ⟨j,b,_,num,by omega,rfl,frame,current,bound,(fr'.reg _ (by decide)).trans val,rfl,Skipped.consume a d .refl⟩

theorem read (tokens : Tokens xs) (cur : Cursor stop (packed xs) s) (d : digit (head xs))
    (budget : need+4+13*size xs ≤ gas) :
    ∃ g t ys v, need ≤ g ∧ exec gas textpc%L.readLineNumber s = exec g (CPU.returnPC s .X30) t ∧
      Frame s t readRegs ∧ Cursor stop (packed ys) t ∧ v ≤ 65529 ∧ t.get .X17 = .ofNat 64 v ∧
      reference (unpack xs) = some (v,(splitArgs (unpack ys)).1) ∧ Skipped xs ys := by
  let a := ((s.put .X17 0).put .X0 10).put .X20 6553
  have fr : Frame s a readRegs := by unfold a; keep_registers
  have initial : Frame s a [.X17,.X0,.X20] := by unfold a; keep_registers
  obtain ⟨k,rfl⟩ := splitGas gas 3
  obtain ⟨g,t,ys,v,left,run,saved,last,le,val,result,rest⟩ :=
    loop tokens (keep cur initial) d (by decide : 0 < 6553) (by simp [a,get_put]) (by simp [a,get_put])
      (by simp [a,get_put]) (gas := k) (need := need) (by omega)
  rw [fr.ret] at run
  rw [start tokens d]
  simp only [Nat.mul_zero,Nat.zero_add] at result
  rw [result]
  refine ⟨g,t,ys,v,left,?_,fr.trans (saved.weaken (by decide)),last,le,val,rfl,rest⟩
  rw [more (textstep%Interactive.Entry.Extended.Reader.L.readLineNumber _),
      more (textstep%Interactive.Entry.Extended.Reader.L.readLineNumber_4 _),
      more (textstep%Interactive.Entry.Extended.Reader.L.readLineNumber_8 _)]
  exact run

theorem run {m : MachineState} {pc : Int64} (a : Tokens xs) (cur : Cursor stop (packed xs) s)
    (d : digit (head xs)) (rep : Block.Represents (located textpc%L.readLineNumber s) m)
    (link : CPU.returnPC s .X30 = pc) (cut : region.cut pc = true) (budget : need+4+13*size xs ≤ gas) :
    ∃ g t u ys v, need ≤ g ∧ Frame s t readRegs ∧ Cursor stop (packed ys) t ∧ v ≤ 65529 ∧
      t.get .X17 = .ofNat 64 v ∧ (∃ tail, Spec.lineNumber (splitArgs (unpack xs)).1 = some (v,tail) ∧
      spaces tail = (splitArgs (unpack ys)).1) ∧ Skipped xs ys ∧
      Block.Represents (located pc t) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨g,t,ys,v,lo,path,fr,last,le,value,answer,rest⟩ := read a cur d budget
  rw [link] at path
  obtain ⟨u,actual,upper,_,same⟩ := Block.reaches rep (path.trans (Block.exit cut g t))
  refine ⟨g,t,u,ys,v,lo,fr,last,le,value,?_,rest,actual,upper,same⟩
  unfold reference at answer
  cases eq : Spec.lineNumber (splitArgs (unpack xs)).1 with
  | none => rw [eq] at answer;contradiction
  | some pair =>
    obtain ⟨n,tail⟩ := pair
    rw [eq,Option.map_some] at answer
    obtain ⟨rfl,same⟩ := Prod.mk.inj (Option.some.inj answer)
    exact ⟨tail,rfl,same⟩

end GWBasic.Proofs.Text.Control.Reference
