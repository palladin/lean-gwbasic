import GWBasic.Proofs.Interactive.Loop.Save
import GWBasic.Proofs.Interactive.Loop.Operands

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Keyword Value spaces NumericType Header)
open Packed Arithmetic
open Stack (base)
open Assignment (name)
open Expression (Consumed)

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop : Nat} {xs ys : Code}
  {v : Value} {j : Fin 26} {kind : NumericType} {rs : List XReg} {start bound : Value}

verify_pc L.forStride .. L.strideValue

def after (p : Spec.Cursor) (xs : Code) := { p with body := (splitArgs xs).2 }

theorem reserve_bound (p : Spec.Cursor) : Expression.reserve p + 240 ≤ reserve p := by
  unfold Expression.reserve reserve
  split <;> omega

/-- State of the two already converted values across a possible STEP
expression. No variable has been changed. -/
structure Limits (s : Spec.State) (m : CPU.State) (kind : NumericType)
    (start bound : Value) : Prop where
  narrow : kind ≠ .double
  room : s.stack.length < Spec.frameLimit
  first : At m 880 start
  lim : At m (base s.stack.length+8) bound
  startKind : start.kind = kind
  boundKind : bound.kind = kind

theorem Limits.keep (v : Limits s m kind start bound) (fr : Frame m t rs) :
    Limits s t kind start bound :=
  ⟨v.narrow,v.room,v.first.same fr.mem,v.lim.same fr.mem,v.startKind,v.boundKind⟩

theorem Limits.move (v : Limits s m kind start bound) (safe : Expression.Protected m t)
    (col : Nat) : Limits {s with column := col} t kind start bound := by
  have fit := Loop.room v.room
  exact ⟨v.narrow,v.room,safe v.first (by rw [span]; have := Packed.size_le start.kind; omega),
    safe v.lim (by dsimp only; rw [span]; have := Packed.size_le bound.kind; omega),v.startKind,v.boundKind⟩

private theorem delimiter : Expression.EndTest pc%L.forStride pc%L.strideValue := by
  constructor
  intro xs m stop gas cur
  let tests : List Test.Case := [⟨.eq,0,pc%L.strideValue⟩,⟨.eq,39,pc%L.strideValue⟩,⟨.ne,58,pc%L.syntax⟩]
  have test : Test.Chain .X1 pc%L.strideValue pc%L.forStride tests := by
    test_chain L.forStride to L.strideValue
  obtain ⟨g,t,lo,run,fr,_⟩ := cur.tests test (gas+1)
  have eq : ∀ b : UInt8, Test.select pc%L.strideValue (CPU.widen b) tests =
      if b = 0 ∨ b = 39 ∨ b = 58 then pc%L.strideValue else pc%L.syntax := by
    unfold tests; decide +kernel
  rw [eq] at run
  simp only [split_empty cur.ok]
  exact ⟨g,t,by omega,run,fr⟩

def complete (s : Spec.State) (p : Spec.Cursor) (xs : Code) (ev : Spec.Evaluation Header) :=
  Spec.evaluate .terminal s p.line ev (launch (after p xs))

theorem stepValue (h : Status s p stop m) (cur : Cursor stop xs m)
    (src : Reach xs) (limits : Limits s m kind start bound)
    (dest : m.get .X2 = .ofNat 64 (slot j kind)) (val : Holds m v)
    (lo : reserve p+560 ≤ gas) :
    Sim (complete s p xs (if (splitArgs xs).1.isEmpty then stride (name j kind) start bound v
      else .error .syntaxError)) (exec gas pc%L.forStride m) := by
  have baseCost := reserve_bound p
  obtain ⟨l,rfl⟩ := splitGas gas 7
  obtain ⟨g,b,left,test,fb⟩ := delimiter.run (gas := l) cur
  rw [test,complete]
  by_cases empty : (splitArgs xs).1 = []
  case neg =>
    rw [ite_eq_right empty,ite_eq_right (by simpa using empty)]
    exact Expression.diagnostic .syntaxError (h.keep fb) (by omega)
  rw [ite_eq_left empty,ite_eq_left (by simpa using empty),stride,bindEval]
  obtain ⟨k,rfl⟩ := splitGas g 1
  obtain ⟨q,rfl⟩ := splitGas k 8
  obtain ⟨r,u,low,step,fu,code⟩ := Assignment.counterWidth ((fb.reg _ (by decide)).trans dest)
    pc%L.strideValue_4 q
  change exec _ _ (b.put .X30 pc%L.strideValue_4) = _ at step
  rw [more (step%L.strideValue _),step]
  have fr := (fb.weaken (by decide)).trans fu
  apply converted stepSite (h.keep fr) (cur.keep fr) ((fr.reg _ (by decide)).trans dest)
    (val.frame fr) code (by omega : reserve p+136+403 ≤ r) (by omega)
  intro z col t w ht ct ft held typed pos fuel
  have edge := split_boundary_part empty
  have st : Status {s with column := col} (after p xs) stop t :=
    ⟨ht.active,ht.place,Expression.reachAfter src edge⟩
  have lim := (limits.keep fr).keep ft
  exact saveStride st ct src edge lim.narrow lim.first lim.lim lim.startKind lim.boundKind typed
    pos held lim.room fuel

verify_pc L.saveLimit_12 .. L.forStep_4

theorem splitKey (k : Keyword) (xs : Code) :
    (∃ tail, (splitArgs xs).1 = .keyword k :: tail) ↔ ∃ tail, xs = .keyword k :: tail := by
  cases xs with
  | nil => simp [splitArgs,Spec.Parser.splitStatement.split]
  | cons x xs =>
    rw [splitArgs,Spec.Parser.splitStatement.split]
    split
    · rename_i h; simp at h; simp [h]
    split
    · rename_i h; simp at h; simp [h]
    simp

theorem afterUsed (used : Consumed xs ys) (p : Spec.Cursor) : after p xs = after p ys := by
  rw [after,after,used.rest]

theorem afterKey (p : Spec.Cursor) (k : Keyword) (xs : Code) :
    after p (.keyword k :: xs) = after p (spaces xs) := by
  rw [after,after,split_cons _ (by simp) (by simp) (by simp),split_spaces]

theorem costKey (k : Keyword) (xs : Code) : Expression.cost (spaces xs) ≤ Expression.cost (.keyword k :: xs) := by
  have suf : spaces xs <:+ .keyword k :: xs :=
    List.IsSuffix.trans (List.dropWhile_suffix _) (List.suffix_cons _ _)
  have := weight_le suf
  have := size_le suf
  unfold Expression.cost
  omega

private theorem defaultStep (no : ¬∃ rest, xs = .keyword .stride :: rest) :
    withStep s (name j kind) start bound xs =
      if xs.isEmpty then stride (name j kind) start bound (.integer 1) else .error .syntaxError := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [withStep]
    · rfl
    · simp
    exact fun ys eq => no ⟨ys,eq⟩

theorem step (ops : Expression.Operators) (h : Status s p stop m) (cur : Cursor stop xs m)
    (src : Reach xs) (limits : Limits s m kind start bound)
    (dest : m.get .X2 = .ofNat 64 (slot j kind))
    (lo : reserve p+13000+Expression.cost xs ≤ gas) :
    Sim (complete s p xs (withStep s (name j kind) start bound (splitArgs xs).1))
      (exec gas pc%L.saveLimit_12 m) := by
  obtain ⟨l,rfl⟩ := splitGas gas 2
  let a := compared m .X1 207
  have fa : Frame m a [] := Frame.refl.cmp
  have test : a.equal = true ↔ ∃ rest, xs = .keyword .stride :: rest := by
    rw [show a.equal = (m.get .X1 == 207) by rfl,beq_iff_eq,cur.val]
    exact (Scan.byte_eq (v := keywordByte .stride)).trans (head_keyword cur.ok)
  execute_pc L.saveLimit_12 .. L.saveLimit_16
  by_cases explicit : ∃ rest, xs = .keyword .stride :: rest
  case neg =>
    rw [ite_eq_right (mt test.mp explicit),defaultStep (mt (splitKey _ _).mp explicit)]
    obtain ⟨k,rfl⟩ := splitGas l 5
    let b := (((a.put .X15 2).put .X14 0).put .X23 0).put .X17 1
    have fb : Frame m b [.X15,.X14,.X23,.X17] := by unfold b a; keep_registers
    have one : Holds b (.integer 1) := by
      refine ⟨?_,?_,?_⟩ <;> simp only [b,get_put,ite_true,reduceCtorEq,ite_false] <;> rfl
    execute_pc L.saveLimit_20 .. L.saveLimit_36
    exact stepValue (h.keep fb) (cur.keep fb) src (limits.keep fb)
      ((fb.reg _ (by decide)).trans dest) one (by omega)
  rw [ite_eq_left (test.mpr explicit)]
  obtain ⟨ys,rfl⟩ := explicit
  have small := costKey .stride ys
  obtain ⟨k,rfl⟩ := splitGas l 1
  obtain ⟨g,b,left,run,fb,cb⟩ := Conditional.afterKeyword (cur.keep fa) pc%L.forStep_4
    (by omega : reserve p+1000+Expression.cost (spaces ys)+7+11500 ≤ k)
  change exec _ _ (a.put .X30 pc%L.forStep_4) = _ at run
  obtain ⟨q,rfl⟩ := splitGas g 1
  rw [more (step%L.forStep _),run,more (step%L.forStep_4 _),complete,afterKey,
    split_cons _ (by simp) (by simp) (by simp)]
  dsimp only
  rw [fullStep,← Expression.full_spaces,← show (splitArgs (spaces ys)).1 =
    spaces (splitArgs ys).1 by rw [split_spaces],bindEval]
  have fr := (fa.weaken (by decide)).trans fb
  have ready := reserve_bound p
  apply operand ops (h.keep fr) cb src.tail.spaces (spaces_twice _)
    ((fr.reg _ (by decide)).trans dest) pc%L.forStride
    (by omega : Expression.reserve p+240 ≤ reserve p+1000) (by omega)
  intro colGas col t v zs used ht ct shape free val pos safe fuel
  rw [afterUsed used]
  exact stepValue ht ct shape ((limits.keep fr).move safe col) pos val (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
