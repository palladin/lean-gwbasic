import GWBasic.Proofs.Interactive.Loop.Limit

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value spaces NumericType)
open Packed Arithmetic
open Assignment (name)
open Expression.Scalar (letter)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop : Nat} {xs : Code} {v : Value}
  {j : Fin 26} {kind : NumericType} {a : Nat}

verify_pc L.forLoop .. L.forLoop_44

private theorem doubleStart (s : Spec.State) (i : Fin 26) (xs : Code) (v : Value) :
    (v.coerceTo .double).bind (withStart s (name i .double) xs) = .error .typeMismatch := by
  cases v <;> rfl

private theorem convertStart (ops : Expression.Operators) (h : Status s p stop m)
    (cur : Cursor stop (.keyword .to :: xs) m) (src : Reach (.keyword .to :: xs))
    (dest : m.get .X2 = .ofNat 64 (slot j kind)) (val : Holds m v)
    (lo : reserve p+26420+Expression.cost (spaces xs) ≤ gas) :
    Sim (complete s p (.keyword .to :: xs)
      ((v.coerceTo kind).bind (withStart s (name j kind) (splitArgs xs).1)))
      (exec gas pc%L.forLoop_36 m) := by
  have enough := reserve_bound p
  obtain ⟨k,rfl⟩ := splitGas gas 1
  obtain ⟨l,rfl⟩ := splitGas k 8
  obtain ⟨g,b,left,run,fb,code⟩ := Assignment.counterWidth dest pc%L.forLoop_40 l
  change exec _ _ (m.put .X30 pc%L.forLoop_40) = _ at run
  obtain ⟨q,rfl⟩ := splitGas g 2
  rw [more (step%L.forLoop_36 _),run]
  execute_pc L.forLoop_40 .. L.forLoop_44
  have test : (compared b .X8 8).equal = true ↔ kind = .double := by
    rw [compared_eq,beq_iff_eq,code]
    cases kind <;> decide
  have fr : Frame m (compared b .X8 8) [.X30,.X8] := fb.cmp
  by_cases dbl : kind = .double
  · rw [ite_eq_left (test.mpr dbl),dbl,doubleStart]
    exact Expression.diagnostic .typeMismatch (h.keep fr) (by omega)
  rw [ite_eq_right (mt test.mp dbl),complete,bindEval]
  apply converted startSite (h.keep fr) (cur.keep fr) ((fr.reg _ (by decide)).trans dest)
    (val.frame fr) code (by omega : reserve p+26000+Expression.cost (spaces xs)+403 ≤ q) (by omega)
  intro z col t v ht ct ft held typed pos fuel
  exact saveStart ops ht ct src dbl pos held typed fuel

private theorem checkTo (ops : Expression.Operators) (h : Status s p stop m)
    (cur : Cursor stop xs m) (src : Reach xs)
    (dest : m.get .X2 = .ofNat 64 (slot j kind)) (val : Holds m v)
    (lo : reserve p+26422+Expression.cost xs ≤ gas) :
    Sim (complete s p xs (initial s (name j kind) (v,(splitArgs xs).1)))
      (exec gas pc%L.forLoop_28 m) := by
  have enough := reserve_bound p
  obtain ⟨k,rfl⟩ := splitGas gas 2
  let a := compared m .X1 204
  have fr : Frame m a [] := Frame.refl.cmp
  have test : a.equal = true ↔ ∃ rest, xs = .keyword .to :: rest := by
    rw [show a.equal = (m.get .X1 == 204) by rfl,beq_iff_eq,cur.val]
    exact (Scan.byte_eq (v := keywordByte .to)).trans (head_keyword cur.ok)
  execute_pc L.forLoop_28 .. L.forLoop_32
  by_cases yes : ∃ rest, xs = .keyword .to :: rest
  case neg =>
    have invalid : initial s (name j kind) (v,(splitArgs xs).1) = .error .syntaxError := by
      rw [initial]
      rintro value rest eq
      exact yes ((splitKey _ _).mp ⟨rest,(Prod.mk.inj eq).2⟩)
    rw [ite_eq_left (by simp; exact Bool.eq_false_iff.mpr (mt test.mp yes)),invalid]
    exact Expression.diagnostic .syntaxError (h.keep fr) (by omega)
  rw [ite_eq_right (by simp only [show (compared m .X1 204).equal = true from test.mpr yes]; decide)]
  obtain ⟨ys,rfl⟩ := yes
  have := costKey .to ys
  rw [split_cons _ (by simp) (by simp) (by simp)]
  dsimp only
  rw [initial]
  exact convertStart ops (h.keep fr) (cur.keep fr) src ((fr.reg _ (by decide)).trans dest)
    (val.frame fr) (by omega)

private theorem equals (ops : Expression.Operators) (h : Status s p stop m)
    (cur : Cursor stop xs m) (src : Reach xs) (dest : m.get .X19 = .ofNat 64 (slot j kind))
    (lo : reserve p+820000 ≤ gas) :
    Sim (complete s p xs (afterName s (name j kind) (splitArgs xs).1))
      (exec gas pc%L.forLoop_8 m) := by
  have enough := reserve_bound p
  obtain ⟨k,rfl⟩ := splitGas gas 3
  let a := compared (m.put .X2 (m.get .X19)) .X1 61
  have fr : Frame m a [.X2] := (Frame.refl.put (by decide)).cmp
  have pos : a.get .X2 = .ofNat 64 (slot j kind) := by simp [a,get_compared,get_put,dest]
  have test : (!a.equal) = true ↔ head xs ≠ 61 := by
    simp only [a,compared_eq,get_put,reduceCtorEq,ite_false,cur.val,Bool.not_eq_true',
      beq_eq_false_iff_ne]
    exact not_congr (Scan.byte_eq (v := 61))
  execute_pc L.forLoop_8 .. L.forLoop_16
  by_cases eq : head xs = 61
  case neg =>
    have ne : ¬begins (.char '=') (splitArgs xs).1 :=
      mt (split_begins (b := 61) cur.ok (by decide) (by decide) (by decide) (by decide)).mpr eq
    rw [ite_eq_left (test.mpr eq),afterName]
    · exact Expression.diagnostic .syntaxError (h.keep fr) (by omega)
    exact fun ys e => ne ⟨ys,e⟩
  rw [ite_eq_right (mt test.mp (not_not_intro eq))]
  obtain ⟨ys,e⟩ : ∃ ys, xs = .char '=' :: ys :=
    (head_char (b := 61) cur.ok (by decide) (by decide)).mp eq
  subst xs
  have len := cur.toBuffer.tail.bound
  have used : leading (packed ys) ≤ size ys := leading_le _
  obtain ⟨q,rfl⟩ : ∃ q, k = q+1+5+leading (packed ys)*5+2 :=
    ⟨k-(8+leading (packed ys)*5),by omega⟩
  obtain ⟨t,read,ft,next⟩ := Expression.nextCall (cur.keep fr).toBuffer (cur.keep fr).ptr
    rfl pc%L.forLoop_24 (q+1)
  change exec _ _ (a.put .X30 pc%L.forLoop_24) = _ at read
  rw [more (step%L.forLoop_20 _),read,more (step%L.forLoop_24 _)]
  have rest : after p (.char '=' :: ys) = after p (spaces ys) := by
    rw [after,after,split_cons _ (by decide) (by decide) (by decide),split_spaces]
  rw [complete,rest,split_cons _ (by decide) (by decide) (by decide)]
  dsimp only
  rw [afterName, Expression.readExpression,← Expression.full_spaces,← show (splitArgs (spaces ys)).1 =
    spaces (splitArgs ys).1 by rw [split_spaces],bindEval]
  have shape := src.tail.spaces
  have := Expression.bound next shape
  apply operand ops ((h.keep fr).keep ft) next shape (spaces_twice _)
    ((ft.reg _ (by decide)).trans pos) pc%L.forLoop_28
    (by omega : Expression.reserve p+240 ≤ reserve p+26500) (by omega)
  intro z col t v zs eaten ht ct shape _ held addr _ fuel
  rw [afterUsed eaten]
  exact checkTo ops ht ct shape addr held (by omega)

private theorem header (ops : Expression.Operators) (h : Status s p stop m)
    (cur : Cursor stop xs m) (src : Reach xs) (lo : reserve p+834000 ≤ gas) :
    Sim (complete s p xs (Spec.header s (splitArgs xs).1)) (exec gas pc%L.forLoop_4 m) := by
  have enough := reserve_bound p
  rw [clauses]
  by_cases valid : letter (head xs)
  · have eq := valid
    unfold letter at eq
    obtain ⟨ys,e⟩ := (head_char (b := head xs) cur.ok (by omega) (by omega)).mp rfl
    generalize head xs = b at valid e
    subst xs
    have name : 65 ≤ (Char.ofNat b.toNat).toNat ∧ (Char.ofNat b.toNat).toNat < 91 := by
      rw [Reader.char_code]; exact valid
    have len := cur.toBuffer.tail.bound
    obtain ⟨k,rfl⟩ : ∃ k, gas = k+6*size ys+24+1 := ⟨gas-(25+6*size ys),by omega⟩
    obtain ⟨g,t,zs,kind,i,left,run,ft,next,sp,ch,_,pos⟩ :=
      Expression.Scalar.call cur src name pc%L.forLoop_8 k
    change exec _ _ (m.put .X30 pc%L.forLoop_8) = _ at run
    rw [more (step%L.forLoop_4 _),run,Expression.Scalar.parsedName src name sp,complete,afterUsed sp.used,ch]
    exact equals ops (h.keep ft) next sp.shape pos (by omega)
  obtain ⟨u,rfl⟩ : ∃ u, gas = u+4+1 := ⟨gas-5,by omega⟩
  have link : Frame m (m.put .X30 pc%L.forLoop_8) [.X30] := Frame.refl.put (by decide)
  obtain ⟨g,t,fuel,step,ft⟩ := Expression.Scalar.validate (cur.keep link) u
  rw [ite_eq_right valid] at step
  rw [more (step%L.forLoop_4 _),step,Expression.Scalar.noName cur src valid]
  exact Expression.diagnostic .syntaxError ((h.keep link).keep ft) (by omega)

theorem forCorrect (ops : Expression.Operators) : Handle (.keyword .forLoop) := by
  intro s p stop gas m xs h start _ cur fuel
  rw [Spec.execute,parse_command start (by decide),Spec.Parser.command]
  change Sim (complete s p (spaces xs) (Spec.header s (splitArgs (spaces xs)).1))
    (exec gas pc%L.forLoop m)
  have bound : reserve p + 834000 + 11500 + 1 ≤ 4260000 + extra p := by
    unfold reserve Search.allowance extra
    split <;> decide
  obtain ⟨j,rfl⟩ := splitGas gas 1
  obtain ⟨g,t,left,step,fr,args⟩ := Conditional.afterKeyword cur pc%L.forLoop_4
    (by omega : reserve p + 834000 + 11500 ≤ j)
  change exec _ _ (m.put .X30 pc%L.forLoop_4) = _ at step
  rw [more (step%L.forLoop _),step]
  exact header ops (h.keep fr) args (h.tokens start).tail.spaces left

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
