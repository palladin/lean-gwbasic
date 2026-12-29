import GWBasic.Proofs.Interactive.Loop.Step

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value spaces NumericType)
open Packed Arithmetic
open Stack (base)
open Assignment (name)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop : Nat} {xs ys : Code}
  {v : Value} {j : Fin 26} {kind : NumericType} {start bound : Value}

verify_pc L.saveLimit .. L.saveLimit_8
verify_pc L.saveStart .. L.saveStart_16

private theorem saveLimit (ops : Expression.Operators) (h : Status s p stop m)
    (cur : Cursor stop xs m) (src : Reach xs)
    (narrow : kind ≠ .double) (first : At m 880 start) (x : start.kind = kind)
    (dest : m.get .X2 = .ofNat 64 (slot j kind)) (val : Holds m bound) (typed : bound.kind = kind)
    (lo : reserve p+13090+Expression.cost xs ≤ gas) :
    Sim (complete s p xs (withBound s (name j kind) start (splitArgs xs).1 bound))
      (exec gas pc%L.saveLimit m) := by
  obtain ⟨k,rfl⟩ := splitGas gas 1
  obtain ⟨l,rfl⟩ := splitGas k 7
  obtain ⟨g,b,left,run,fb,ptr⟩ := available h.active.frames pc%L.saveLimit_4 l
  change exec _ _ (m.put .X30 pc%L.saveLimit_4) = _ at run
  rw [more (step%L.saveLimit _),run,withBound]
  by_cases full : s.stack.length ≥ Spec.frameLimit
  · have := reserve_bound p
    rw [ite_eq_left full,ite_eq_left full]
    exact Expression.diagnostic .memory (h.keep fb) (by omega)
  rw [ite_eq_right full,ite_eq_right full]
  have ok := Nat.lt_of_not_ge full
  have fit := room ok
  have short := narrowBytes narrow
  obtain ⟨a,rfl⟩ := splitGas g 2
  obtain ⟨q,rfl⟩ := splitGas a 80
  let u := b.put .X19 (b.get .X8+8)
  have fu : Frame b u [.X19] := Frame.refl.put (by decide)
  have pos : u.get .X19 = .ofNat 64 (base s.stack.length + 8) := by
    rw [show u.get .X19 = b.get .X8+8 by simp [u,get_put],ptr ok,BitVec.ofNat_add]; rfl
  obtain ⟨r,t,low,write,w⟩ := writeAt pos ((val.frame fb).frame fu) (by rw [typed]; omega)
    pc%L.saveLimit_12 q
  change exec _ _ (u.put .X30 pc%L.saveLimit_12) = _ at write
  have len := (span bound).trans (congrArg bytes typed)
  have mem := w.preserve (by omega) ((first.same fb.mem).same fu.mem)
    (by rw [span,x]; omega) (.inr (by omega))
  obtain ⟨ht,ct⟩ := scratch ((h.keep fb).keep fu) ((cur.keep fb).keep fu) w
    (.inl ⟨by omega,by omega⟩)
  rw [more (step%L.saveLimit_4 _),more (step%L.saveLimit_8 _),write]
  exact step ops ht ct src ⟨narrow,ok,mem,w.bytes (by omega),x,typed⟩
    ((w.reg _ (by decide)).trans ((fu.reg _ (by decide)).trans ((fb.reg _ (by decide)).trans dest)))
    (by omega)

private theorem convertLimit (ops : Expression.Operators) (h : Status s p stop m)
    (cur : Cursor stop xs m) (src : Reach xs)
    (narrow : kind ≠ .double) (first : At m 880 start) (x : start.kind = kind)
    (dest : m.get .X2 = .ofNat 64 (slot j kind)) (val : Holds m v)
    (lo : reserve p+13502+Expression.cost xs ≤ gas) :
    Sim (complete s p xs (limit s (name j kind) start (v,(splitArgs xs).1)))
      (exec gas pc%L.saveStart_16 m) := by
  have enough := reserve_bound p
  obtain ⟨k,rfl⟩ := splitGas gas 1
  obtain ⟨l,rfl⟩ := splitGas k 8
  obtain ⟨g,b,left,run,fb,code⟩ := Assignment.counterWidth dest pc%L.saveStart_20 l
  change exec _ _ (m.put .X30 pc%L.saveStart_20) = _ at run
  rw [more (step%L.saveStart_16 _),run,complete,limit,bindEval]
  apply converted limitSite (h.keep fb) (cur.keep fb) ((fb.reg _ (by decide)).trans dest)
    (val.frame fb) code (by omega : reserve p+13090+Expression.cost xs+403 ≤ g) (by omega)
  intro r col t w ht ct ft held typed pos fuel
  exact saveLimit ops ht ct src narrow ((first.same fb.mem).same ft.mem) x pos held typed fuel

theorem saveStart (ops : Expression.Operators) (h : Status s p stop m)
    (cur : Cursor stop (.keyword .to :: xs) m) (src : Reach (.keyword .to :: xs))
    (narrow : kind ≠ .double) (dest : m.get .X2 = .ofNat 64 (slot j kind))
    (val : Holds m start) (typed : start.kind = kind)
    (lo : reserve p+26000+Expression.cost (spaces xs) ≤ gas) :
    Sim (complete s p (.keyword .to :: xs) (withStart s (name j kind) (splitArgs xs).1 start))
      (exec gas pc%L.saveStart m) := by
  have enough := reserve_bound p
  have short := narrowBytes narrow
  obtain ⟨a,rfl⟩ := splitGas gas 2
  obtain ⟨l,rfl⟩ := splitGas a 80
  let b := m.put .X19 880
  have fb : Frame m b [.X19] := Frame.refl.put (by decide)
  obtain ⟨g,t,left,run,w⟩ := writeAt (m := b) (i := 880) (by simp [b,get_put])
    (val.frame fb) (by rw [typed]; omega) pc%L.saveStart_8 l
  change exec _ _ (b.put .X30 pc%L.saveStart_8) = _ at run
  have len := (span start).trans (congrArg bytes typed)
  have stored := w.bytes (by omega)
  obtain ⟨ht,ct⟩ := scratch (h.keep fb) (cur.keep fb) w (.inr ⟨Nat.le_refl _,by omega⟩)
  obtain ⟨k,rfl⟩ := splitGas g 1
  obtain ⟨q,u,low,read,fu,cu⟩ := Conditional.afterKeyword ct pc%L.saveStart_12
    (by omega : reserve p+13600+Expression.cost (spaces xs)+7+11500 ≤ k)
  change exec _ _ (t.put .X30 pc%L.saveStart_12) = _ at read
  obtain ⟨r,rfl⟩ := splitGas q 1
  rw [more (step%L.saveStart _),more (step%L.saveStart_4 _),run,
    more (step%L.saveStart_8 _),read,more (step%L.saveStart_12 _)]
  rw [complete,afterKey,withStart,ite_eq_right (by simp [name,narrow]), Expression.readExpression,
    ← Expression.full_spaces,← show (splitArgs (spaces xs)).1 =
      spaces (splitArgs xs).1 by rw [split_spaces],bindEval]
  have pos := (fu.reg _ (by decide)).trans ((w.reg _ (by decide)).trans ((fb.reg _ (by decide)).trans dest))
  apply operand ops (ht.keep fu) cu src.tail.spaces (spaces_twice _) pos pc%L.saveStart_16
    (by omega : Expression.reserve p+240 ≤ reserve p+13600) (by omega)
  intro z col d v ys used hd cd shape _ held addr safe fuel
  rw [afterUsed used]
  exact convertLimit ops hd cd shape narrow (safe (stored.same fu.mem) (by omega)) typed
    addr held (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
