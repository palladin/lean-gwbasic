import GWBasic.Proofs.Interactive.Loop.Find
import GWBasic.Proofs.Interactive.Control.Alternative

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Spec (spaces NumericType Counter iterate)
open Packed Arithmetic
open Stack (base tagOf Parameters)
open Assignment (name)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop : Nat} {c : Counter}
  {j : Fin 26} {kind : NumericType} {fs : List Spec.Frame}

/-- The name stored in the frame has already been checked when entering
FOR. Re-reading it at NEXT consumes exactly the same suffix. -/
private theorem matched (ih : Seek fs) (h : Status {s with stack := .loop c :: fs} p stop m)
    (cur : Cursor stop p.body m) (params : Parameters c m (base fs.length) j kind)
    (ptr : m.get .X8 = .ofNat 64 (base fs.length)) (tag : m.get .X2 = CPU.widen (tagOf j kind))
    (valid : ∀ x tail, Spec.variable? p.body = some (x,tail) → x = c.name)
    (lo : cost p fs + 27900 ≤ gas) :
    Sim (Spec.evaluate .terminal s p.line (add s c) (post p (arguments p.body) c fs))
      (exec gas pc%L.nextCounter m) := by
  obtain ⟨l,rfl⟩ := splitGas gas 2
  obtain ⟨a,step,fa,pos⟩ := decode tag l
  obtain ⟨g,t,left,run,ft,next,src⟩ := checking.run (cur.keep fa) h.source pos
    (by omega : cost p fs + 11530+2550+13801 ≤ l)
  have no : mismatch p.body (name j kind) = false := by
    unfold mismatch
    cases eq : Spec.variable? p.body with
    | none => rfl
    | some pair =>
      rcases pair with ⟨x,tail⟩
      simp [valid _ _ eq,show c.name = name j kind from params.name]
  rw [step,run,no,ite_eq_right (by decide),← evaluation s p _ _ _ (.loop c :: fs)]
  exact runIncrement ((h.keep fa).keep ft) next rfl (keepParams (keepParams params fa) ft)
    ((ft.reg _ (by decide)).trans pos)
    ((ft.reg _ (by decide)).trans ((fa.reg _ (by decide)).trans ptr))
    (success ih src p c) (by unfold cost; omega) left

private theorem loop (ih : Seek fs) (h : Status {s with stack := .loop c :: fs} p stop m)
    (cur : Cursor stop p.body m) (params : Parameters c m (base fs.length) j kind)
    (ptr : m.get .X8 = .ofNat 64 (base fs.length)) (tag : m.get .X2 = CPU.widen (tagOf j kind))
    {last row : Nat} (buf : Buffer last c.exit.body m)
    (origin : Stack.Origin s.work.lines last c.exit.line c.exit.following row)
    (mem : bytesAt m (base fs.length+12) (Stack.word (address last c.exit.body)))
    (valid : ∀ x tail, Spec.variable? c.exit.body = some (x,tail) → x = c.name)
    (lo : cost p fs + 28000 ≤ gas) :
    Sim (iterate.loop .terminal (.loop c :: fs) p s) (exec gas pc%L.seekLoop_28 m) := by
  have room := topRoom h.active (c := c) (fs := fs) rfl
  obtain ⟨l,rfl⟩ := splitGas gas 9
  obtain ⟨a,step,fa⟩ := position ptr (by omega) buf.fits mem cur l
  have key := samePosition h.active h.place origin cur.toBuffer buf
  rw [step,Spec.iterate.loop]
  by_cases eq : address stop p.body = address last c.exit.body
  · obtain ⟨line,body⟩ := key.mp eq
    rw [ite_eq_left eq,ite_eq_right (by simp [line,body])]
    exact matched ih (h.keep fa) (cur.keep fa) (keepParams params fa)
      ((fa.reg _ (by decide)).trans ptr) ((fa.reg _ (by decide)).trans tag)
      (by rw [body]; exact valid) (by omega)
  have diff : (c.exit.line != p.line || c.exit.body != p.body) = true := by
    by_cases line : c.exit.line = p.line
    · have diff : c.exit.body ≠ p.body := fun e => eq (key.mpr ⟨line.symm,e.symm⟩)
      simp [diff]
    simp [line]
  rw [ite_eq_left diff,ite_eq_right eq]
  obtain ⟨k,rfl⟩ := splitGas l 1
  obtain ⟨q,rfl⟩ := splitGas k 5
  obtain ⟨t,run,ht,ct,_,_⟩ := Stack.drop (h.keep fa) (cur.keep fa) rfl
    ((fa.reg _ (by decide)).trans ptr) pc%L.seekLoop_68 q
  obtain ⟨g,rfl⟩ := splitGas q 1
  change exec _ _ (a.put .X30 pc%L.seekLoop_68) = _ at run
  rw [more (step%L.seekLoop_64 _),run,more (step%L.seekLoop_68 _)]
  exact ih ht ct (by omega)

/-- A failed NEXT search discards the stack. The diagnostic uses the
original line and column, even after the search has popped frames. -/
private theorem unmatched {stack : List Spec.Frame} (h : Active {s with stack} p.line m)
    (lo : 211 ≤ gas) :
    Sim (Spec.report .terminal s p.line .nextWithoutFor) (exec gas pc%L.noFor m) :=
  report (s := {s with stack}) (d := .nextWithoutFor) h (.inl (by decide)) lo

theorem seek (frames : List Spec.Frame) : Seek frames := by
  induction frames with
  | nil =>
    intro s p stop m gas h _ lo
    unfold cost at lo
    have := Expression.reserve_le p
    obtain ⟨j,rfl⟩ := splitGas gas 8
    obtain ⟨t,run,fr,_⟩ := lookup.run h j
    rw [run,ite_eq_left rfl,Spec.iterate.loop]
    exact unmatched (h.keep fr).active (by omega)
  | cons f fs ih =>
    intro s p stop m gas h cur lo
    have room := Expression.reserve_le p
    have fit : fs.length+1 ≤ 10 := h.active.frames.fits
    have enough : cost p fs + 30000 ≤ gas := by
      simpa only [cost,List.length_cons,Nat.mul_add,Nat.mul_one,← Nat.add_assoc] using lo
    obtain ⟨j,rfl⟩ := splitGas gas 8
    obtain ⟨t,run,fr,ptr⟩ := lookup.run h j
    rw [run,ite_eq_right (by simp)]
    change t.get .X8 = .ofNat 64 (232+24*(fs.length+1)) at ptr
    rw [show 232+24*(fs.length+1) = base fs.length by unfold base; omega] at ptr
    have ht := h.keep fr
    have small : base fs.length < 65536 := by unfold base; omega
    obtain ⟨k,rfl⟩ := splitGas j 4
    have cell : Stack.Cell s.work.lines t (base fs.length) f := by
      cases ht.active.frames.cells with
      | cons head _ => exact head
    cases cell with
    | sub slot _ =>
      obtain ⟨u,first,fu,_⟩ := readTag ptr small slot k
      rw [first,ite_eq_left rfl,Spec.iterate.loop]
      unfold cost at enough
      exact unmatched (ht.keep fu).active (by omega)
    | loop ne slot _ data =>
      obtain ⟨u,first,fu,tag⟩ := readTag ptr small slot k
      rw [first,ite_eq_right ne]
      obtain ⟨_,_,_,_,rfl,params,buf,_,origin,mem,valid⟩ := data
      exact loop ih (ht.keep fu) ((cur.keep fr).keep fu) (keepParams params fu)
        ((fu.reg _ (by decide)).trans ptr) tag (buf.keep fu.mem) origin (mem.same fu.mem)
        valid (by omega)

theorem nextCorrect : Handle (.keyword .nextLoop) := by
  intro s p stop gas m xs h start _ cur fuel
  have parse : Spec.parseStatement p.body = .ok (.nextLoop (spaces xs),[]) := by
    rw [Spec.parseStatement,start]; rfl
  rw [Spec.execute,parse]
  change Sim (Spec.iterate .terminal s {p with body := spaces xs}) (exec gas pc%L.nextLoop m)
  obtain ⟨j,rfl⟩ := splitGas gas 1
  obtain ⟨g,t,left,step,fr,args⟩ := Conditional.afterKeyword cur pc%L.seekLoop
    (by omega : 2246000 + 11500 ≤ j)
  change exec j pc%L.nextChar (m.put .X30 pc%L.seekLoop) = _ at step
  rw [more (step%L.nextLoop _),step,Spec.iterate]
  have fit : s.stack.length ≤ 10 := h.active.frames.fits
  refine seek s.stack ⟨(h.keep fr).active,(h.keep fr).place,(h.tokens start).tail.spaces⟩ args ?_
  unfold cost Expression.reserve; split <;> omega

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
