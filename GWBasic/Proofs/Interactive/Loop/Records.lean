import GWBasic.Proofs.Interactive.Loop.Scan
import GWBasic.Proofs.Interactive.Control.Begin

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop.Search

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code spaces Line)
open Store (records start)

variable {s : Spec.State} {m : CPU.State} {gas stop budget : Nat} {xs : Code} {loc : Option Nat}

verify_pc L.nextChar
verify_pc L.scanLoopLine .. L.scanLoopLine_52

variable {l : Line} {pre post : List Line}

/-- No record follows a direct command. For stored code the end of
the record is the byte just before the next row or the program end. -/
theorem endOfRow (h : Active s loc m 1) (place : Place s.work m stop loc [])
    (cur : Cursor stop [] m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) pc%L.scanLoopLine m = exec g pc%L.unmatchedFor t ∧
      Frame m t [.X10] := by
  execute_pc L.scanLoopLine .. L.scanLoopLine_4
  cases place with
  | direct =>
    rw [ite_eq_left (by simp [compared_eq,h.direct,mode])]
    exact ⟨_,_,by omega,rfl,Frame.refl.cmp⟩
  | @stored pre l rest cut _ endPtr =>
    rw [ite_eq_right (by simp [compared_eq,h.direct,mode])]
    have idx : m.get .X4 = .ofNat 64 stop := cur.ptr
    have eq : start s.work.lines = stop+1 := by
      rw [cut,← endPtr]; simp [start,records,Nat.add_assoc]
    execute_pc L.scanLoopLine_8 .. L.scanLoopLine_16
    rw [ite_eq_left (by simp [compared_ge,get_compared,get_put,idx,h.limit,eq,BitVec.ofNat_add])]
    refine ⟨gas,_,Nat.le_refl _,rfl,?_⟩
    keep_registers

abbrev rowRegs : List XReg := [.X10,.X12,.X4,.X27,.X0,.X5,.X1,.X30]

private theorem openRow (h : Active s loc m 1) (cut : s.work.lines = pre ++ l :: post)
    (pos : m.get .X10 = .ofNat 64 (start pre)) (gas : Nat) :
    ∃ t, exec (gas+7) pc%L.scanLoopLine_20 m = exec gas pc%L.scanLoopLine_48 t ∧
      Frame m t [.X12,.X4,.X27,.X0,.X5] ∧ t.get .X12 = .ofNat 64 l.number ∧
      t.get .X4 = .ofNat 64 (start pre+1) ∧ t.get .X5 = flag false := by
  obtain ⟨small,_,_,fit,line⟩ := h.recordAt cut
  rw [record, List.append_assoc,bytesAt.append] at line
  rw [Store.record_length] at fit
  have data : bytesAt m (start pre) [l.number.toUInt8, (l.number >>> 8).toUInt8] := line.1
  obtain ⟨lo,tail⟩ := bytesAt.cons.mp data
  have high := (bytesAt.cons.mp tail).1
  have next : BitVec.ofNat 64 (start pre) + 1 = .ofNat 64 (start pre + 1) := by
    rw [BitVec.ofNat_add (start pre) 1]; rfl
  execute_pc L.scanLoopLine_20 .. L.scanLoopLine_44
  refine ⟨_,rfl,?_,?_,?_,?_⟩
  · keep_registers
  all_goals simp only [get_put,read_put,ite_true,reduceCtorEq,ite_false,pos,
    small_mask (by omega : start pre < 65536),lo,next,
    small_mask (by omega : start pre + 1 < 65536),high,Store.header (by omega : l.number ≤ 65535)]
  rfl

private theorem first (buf : Buffer stop xs m)
    (ptr : m.get .X4 + 1 = .ofNat 64 (address stop xs)) (gas : Nat) :
    ∃ t, exec (gas+5+leading (packed xs)*5+3) pc%L.scanLoopLine_48 m =
      exec gas pc%L.findNext t ∧ Frame m t Expression.nextRegs ∧ Cursor stop (spaces xs) t := by
  let a := (m.put .X30 pc%L.scanLoopLine_52).put .X4 (m.get .X4+1)
  have fa : Frame m a Expression.nextRegs := (Frame.refl.put (by decide)).put (by decide)
  obtain ⟨t,run,ft,cur⟩ := Expression.skip (buf.keep fa.mem) (by simp only [a,get_put,ite_true,reduceCtorEq,ite_false,ptr]) (gas+1)
  rw [show CPU.returnPC a .X30 = pc%L.scanLoopLine_52 by simp [CPU.returnPC,a,get_put]; rfl] at run
  rw [show gas+5+leading (packed xs)*5+3 = gas+1+5+leading (packed xs)*5+2 by omega,
    more (step%L.scanLoopLine_48 _),more (step%L.nextChar _)]
  rw [get_put,ite_eq_right (by decide)]
  exact ⟨t,run.trans (more (step%L.scanLoopLine_52 _)),fa.trans (ft.weaken (by decide)),cur⟩

private theorem advance (h : Active s loc m 1) (place : Place s.work m stop loc (l::post))
    (cur : Cursor stop [] m) (gas : Nat) :
    ∃ t pre, exec (gas+5) pc%L.scanLoopLine m = exec gas pc%L.scanLoopLine_20 t ∧
      Frame m t [.X10] ∧ s.work.lines = pre ++ l :: post ∧
      t.get .X10 = .ofNat 64 (start pre) ∧ t.get .X24 = 1 := by
  cases place with
  | @stored pre prev rest split _ endPtr =>
    have cut : s.work.lines = (pre ++ [prev]) ++ l :: post := by simp [split]
    have addr : start (pre ++ [prev]) = stop+1 := by
      rw [← endPtr]; simp [start,records,Nat.add_assoc]
    obtain ⟨limit,fits,_⟩ := h.suffix cut
    have le : start (pre ++ [prev]) < start (pre ++ [prev]) + (records (l::post)).length := by
      have len : (records (l::post)).length = (record l).length + (records post).length := List.length_append
      rw [len,Store.record_length]; omega
    have small : stop+1 < 65536 := by omega
    have pos : (m.get .X4 + 1) = .ofNat 64 (start (pre ++ [prev])) := by
      rw [addr,show m.get .X4 = .ofNat 64 stop from cur.ptr,BitVec.ofNat_add stop 1]; rfl
    execute_pc L.scanLoopLine .. L.scanLoopLine_4
    rw [ite_eq_right (by simp [compared_eq,h.direct,mode])]
    execute_pc L.scanLoopLine_8 .. L.scanLoopLine_16
    rw [ite_eq_right (by
      simp only [compared_ge,get_put,get_compared,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
        pos,limit,decide_eq_true_eq]
      rw [Store.ofNat_ge (by omega) (by omega)]; omega)]
    refine ⟨_,_,rfl,?_,cut,?_,?_⟩
    · keep_registers
    · simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false,pos]
    simp [get_put,get_compared,h.direct,mode]

theorem nextRow (h : Active s loc m 1) (place : Place s.work m stop loc (l::post))
    (cur : Cursor stop [] m)
    (lo : budget+20+5*leading (packed l.body) ≤ gas) :
    ∃ g t last, budget ≤ g ∧ exec gas pc%L.scanLoopLine m = exec g pc%L.findNext t ∧
      Frame m t rowRegs ∧ Status s ⟨some l.number,l.body,post⟩ last t 1 ∧
      Cursor last (spaces l.body) t ∧ t.get .X5 = flag false := by
  obtain ⟨j,rfl⟩ := splitGas gas 5
  obtain ⟨a,pre,step,fa,cut,pos,direct⟩ := advance h place cur j
  obtain ⟨k,rfl⟩ := splitGas j 7
  obtain ⟨b,read,fb,num,ptr,clear⟩ := openRow (h.keep fa) cut pos k
  obtain ⟨small,src,len,fit,line⟩ := h.recordAt cut
  rw [record,List.append_assoc,bytesAt.append] at line
  rw [Store.record_length] at fit
  change start pre + (3+size l.body) ≤ 61324 at fit
  have low : 1024 ≤ start pre := Nat.le_add_right _ _
  have mem := Buffer.atStart (Store.source_ok src) len (by omega : 1024 ≤ start pre+2)
    (by omega) line.2 (.inl (by omega))
  obtain ⟨g,rfl⟩ : ∃ g, k = g+5+leading (packed l.body)*5+3 :=
    ⟨k-(8+leading (packed l.body)*5),by omega⟩
  have idx : b.get .X4+1 = .ofNat 64 (address (start pre+2+size l.body) l.body) := by
    rw [ptr,address,Nat.add_sub_cancel,BitVec.ofNat_add (start pre+1) 1]; rfl
  obtain ⟨t,run,ft,ct⟩ := first ((mem.keep fa.mem).keep fb.mem) idx g
  have fr : Frame m t rowRegs :=
    ((fa.weaken (by decide)).trans (fb.weaken (by decide))).trans (ft.weaken (by decide))
  have limit := (fr.reg .X11 (by decide)).trans h.limit
  have work := transfer h.stored fr.mem (fr.reg _ (by decide)) (by rw [← program_size]; exact limit)
  have act : Active s (some l.number) t 1 := by
    refine ⟨h.valid,work,limit,h.width,(fr.reg _ (by decide)).trans h.column,
      (ft.reg _ (by decide)).trans ((fb.reg _ (by decide)).trans direct),h.frames.same fr.mem,?_⟩
    rintro n ⟨⟩
    exact ⟨small,(ft.reg _ (by decide)).trans num⟩
  refine ⟨g,t,_,by omega,step.trans (read.trans run),fr,⟨act,
    .stored cut ((ft.reg _ (by decide)).trans ((fb.reg _ (by decide)).trans pos)) ?_,
    .first src⟩,ct,(ft.reg _ (by decide)).trans clear⟩
  rw [Store.record_length]
  change start pre + (3+size l.body) = _; omega

end GWBasic.Proofs.Interactive.Entry.Flow.Loop.Search
