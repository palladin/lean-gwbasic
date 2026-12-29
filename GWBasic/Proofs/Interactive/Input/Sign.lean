import GWBasic.Proofs.Interactive.Input.Atom

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value spaces)
open Packed
open Expression (nextCall)

variable {m : CPU.State} {gas stop budget : Nat} {xs ys : Code} {sign : Bool}

verify_pc L.inputField_40 .. L.fieldSign_16

private def parsedField (sign : Option Bool) (ts : Code) : Field := do
  if sign.isSome && (ts.head? == some .hex || ts.head? == some .octal) then none else
  match ts with
  | [] | .char ',' :: _ => some (.integer 0,ts)
  | .numeric _ :: _ | .hex :: _ | .octal :: _ | .char '.' :: _ =>
    let .ok (.literal value, tail) := Spec.Parser.primary ts | none
    return (if sign.getD false then value.negate else value, tail)
  | _ => none

private theorem asAtom (sign : Option Bool) (ts : Code) :
    parsedField sign ts =
      if sign.isSome && radix ts then none else atom (sign.getD false) ts := by
  cases ts with
  | nil => cases sign <;> rfl
  | cons x xs =>
    cases x with
    | numeric | keyword => cases sign <;> rfl
    | hex | octal =>
      cases sign with
      | some => rfl
      | none =>
        simp [parsedField,Spec.Parser.primary,Spec.Parser.based,atom,literal,Expression.Radix.Base.radix,
          bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
        split <;> rename_i h <;> split at h <;> simp_all
    | char c =>
      by_cases dot : c = '.'
      · subst c; cases sign <;> rfl
      by_cases comma : c = ','
      · subst c; cases sign <;> rfl
      cases sign <;> simp [parsedField,radix,atom,dot,comma]

private theorem unsignedSpec (plain : ¬∃ ys, spaces xs = .char '+' :: ys)
    (pos : ¬∃ ys, spaces xs = .char '-' :: ys) : Spec.field xs = atom false (spaces xs) := by
  rw [Spec.field]
  generalize spaces xs = ts at *
  have atomEq : parsedField none ts = atom false ts := asAtom none ts
  rw [← atomEq]
  cases ts with
  | nil => rfl
  | cons x ys =>
    cases x with
    | char c =>
      have neg : c ≠ '-' := by intro e; exact pos ⟨ys, by rw [e]⟩
      have plus : c ≠ '+' := by intro e; exact plain ⟨ys, by rw [e]⟩
      split
      rename_i h
      simp [neg,plus] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    | _ => rfl

private theorem signedSpec {c : Char} (eq : spaces xs = .char c :: ys)
    (ch : c = if sign then '-' else '+') :
    Spec.field xs = if radix (spaces ys) then none else atom sign (spaces ys) := by
  subst c
  rw [Spec.field,eq]
  cases sign
  · exact asAtom (some false) (spaces ys)
  · exact asAtom (some true) (spaces ys)

private theorem testRadix (ok : Store.CodeOK xs) :
    head xs = 11 ∨ head xs = 12 ↔ radix xs = true := by
  cases xs with
  | nil => decide
  | cons x xs =>
    rw [head_cons]
    cases x with
    | hex | octal => exact iff_of_true (by first | exact .inl rfl | exact .inr rfl) rfl
    | numeric v => cases v <;> simp [radix,Store.tag,tokenBytes,Value.kind]
    | char c =>
      have eq := Store.printable_byte (ok c (by simp))
      have low := (ok c (by simp)).1
      refine iff_of_false ?_ (by simp [radix])
      change (Store.tag (.char c)).toNat = _ at eq
      rintro (e|e) <;> rw [e] at eq <;> simp at eq <;> omega
    | keyword k =>
      have high := high_keyword k
      change 128 ≤ (Store.tag (.keyword k)).toNat at high
      refine iff_of_false ?_ (by simp [radix])
      rintro (e|e) <;> rw [e] at high <;> contradiction

private theorem afterSign {c : Char} (cur : At stop (.char c :: xs) m)
    (pass : passId m) (neg : m.get .X5 = if sign then 1 else 0)
    (lo : budget+cost (.char c :: xs)+470 ≤ gas) :
    Reading budget stop m (if radix (spaces xs) then none else atom sign (spaces xs))
      (exec gas pc%L.fieldSign m) := by
  have ch := charge cur.ok.tail
  have diff : cost (.char c :: xs) = 40 + cost xs := by
    unfold cost; rw [size_cons,show (tokenBytes (.char c)).length = 1 from rfl]; omega
  obtain ⟨j,rfl⟩ : ∃ j, gas = j+5+leading (packed xs)*5+1+1 :=
    ⟨gas-(7+leading (packed xs)*5),by omega⟩
  obtain ⟨a,step,fr,after⟩ := nextCall cur.toBuffer cur.ptr rfl pc%L.fieldSign_4 j
  change exec _ _ (m.put .X30 pc%L.fieldSign_4) = _ at step
  have chain : Test.Chain .X1 pc%L.fieldAtom pc%L.fieldSign_4
      [⟨.eq,11,pc%L.redoInput⟩,⟨.eq,12,pc%L.redoInput⟩] := by
    test_chain L.fieldSign_4 to L.fieldAtom
  obtain ⟨k,rfl⟩ := splitGas j 4
  obtain ⟨g,t,left,ft,run⟩ := chain.run a k
  have eq : ∀ b : UInt8, Test.select pc%L.fieldAtom (CPU.widen b)
      [⟨.eq,11,pc%L.redoInput⟩,⟨.eq,12,pc%L.redoInput⟩] =
      (if b = 11 ∨ b = 12 then pc%L.redoInput else pc%L.fieldAtom) := by decide +kernel
  simp only [after.val,eq,testRadix after.ok] at run
  change exec (k+4) _ _ = _ at run
  have f := fr.trans (ft.weaken (by decide))
  rw [more (step%L.fieldSign _),step,run]
  split
  · exact .bad (by omega) rfl (f.weaken (by decide)) noneBad
  · rename_i no
    exact (readAtom (after.keep ft) (passKeep pass f) ((f.reg _ (by decide)).trans neg)
      (fun r => False.elim (no r)) (by omega : budget+cost (spaces xs)+470 ≤ g)).before rfl f

/-- The optional sign belongs to a field. In particular a signed
hexadecimal or octal spelling is rejected before the radix loop. -/
theorem readField (cur : At stop (spaces xs) m) (pass : passId m)
    (lo : budget+cost (spaces xs)+476 ≤ gas) :
    Reading budget stop m (Spec.field xs) (exec gas pc%L.inputField_40 m) := by
  obtain ⟨j,rfl⟩ := splitGas gas 3
  let a := compared (m.put .X5 0) .X1 43
  have fa : Frame m a [.X5] := (Frame.refl.put (by decide)).cmp
  have first : a.equal = true ↔ ∃ ys, spaces xs = .char '+' :: ys := by
    simp only [a,compared_eq,get_put,reduceCtorEq,ite_false,cur.val,beq_iff_eq]
    exact (Scan.byte_eq (b := head (spaces xs)) (v := 43)).trans
      (head_char cur.ok (by decide) (by decide))
  execute_pc L.inputField_40 .. L.inputField_48
  by_cases plus : ∃ ys, spaces xs = .char '+' :: ys
  · rw [ite_eq_left (first.mpr plus)]
    obtain ⟨ys,eq⟩ := plus
    rw [signedSpec (sign := false) eq rfl]
    rw [eq] at cur lo
    exact (afterSign (sign := false) (cur.keep fa) (passKeep pass fa)
      (by simp [a,get_compared,get_put]) (by omega : budget+cost (.char '+' :: ys)+470 ≤ j)).before rfl fa
  rw [ite_eq_right (mt first.mp plus)]
  obtain ⟨k,rfl⟩ := splitGas j 2
  let b := compared a .X1 45
  have fb : Frame m b [.X5] := fa.cmp
  have test : b.equal = true ↔ ∃ ys, spaces xs = .char '-' :: ys := by
    simp only [b,compared_eq,fa.reg .X1 (by decide),cur.val,beq_iff_eq]
    exact (Scan.byte_eq (b := head (spaces xs)) (v := 45)).trans
      (head_char cur.ok (by decide) (by decide))
  execute_pc L.inputField_52 .. L.inputField_56
  by_cases minus : ∃ ys, spaces xs = .char '-' :: ys
  · have no : ¬(!b.equal) = true := by rw [test.mpr minus]; decide
    rw [ite_eq_right no]
    obtain ⟨u,rfl⟩ := splitGas k 1
    rw [more (step%L.inputField_60 _)]
    obtain ⟨ys,eq⟩ := minus
    rw [signedSpec (sign := true) eq rfl]
    rw [eq] at cur lo
    have fc : Frame m (b.put .X5 1) [.X5] := fb.put (by decide)
    exact (afterSign (sign := true) (cur.keep fc) (passKeep pass fc)
      (by simp [get_put]) (by omega : budget+cost (.char '-' :: ys)+470 ≤ u)).before rfl fc
  have yes : (!b.equal) = true := by simp [Bool.eq_false_iff,test,minus]
  rw [ite_eq_left yes,unsignedSpec plus minus]
  exact (readAtom (sign := false) (cur.keep fb) (passKeep pass fb)
    (by simp [b,a,get_compared,get_put]) (fun _ => rfl)
    (by omega : budget+cost (spaces xs)+470 ≤ k)).before rfl fb

end GWBasic.Proofs.Interactive.Entry.Flow.Input
