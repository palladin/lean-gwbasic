import GWBasic.Proofs.Interactive.Print.Quoted

namespace GWBasic.Proofs.Interactive.Entry.Flow.Printing

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code)

variable {m t : CPU.State} {stop : Nat} {xs ys tail : Code} {cs : List Char} {rs : List XReg}

verify_pc L.printString .. L.stringByte_28

private theorem test : Test.Chain .X1 pc%L.stringByte_24 pc%L.stringByte_8 [⟨.eq,0,pc%L.stringEnd⟩,⟨.eq,34,pc%L.stringEnd⟩] := by
  test_chain L.stringByte_8 to L.stringByte_24

private theorem check (buf : Buffer stop xs m) (pos : m.get .X4 = .ofNat 64 (address stop xs))
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+6) pc%L.stringByte m =
      exec g (if head xs = 0 ∨ head xs = 34 then pc%L.stringEnd else pc%L.stringByte_24) t ∧
      Frame m t scanRegs ∧ Cursor stop xs t := by
  have load : ∃ t, exec (gas+6) pc%L.stringByte m = exec (gas+4) pc%L.stringByte_8 t ∧
      Frame m t scanRegs ∧ Cursor stop xs t := by
    execute_pc L.stringByte .. L.stringByte_4
    refine ⟨_,rfl,?_,buf.keep rfl,?_,?_⟩
    · keep_registers
    · simp [get_put,pos]
    · simp [get_put,read_put,pos,small_mask buf.fits,buf.read]
  obtain ⟨a,step,fa,cur⟩ := load
  have select : ∀ b : UInt8, Test.select pc%L.stringByte_24 (CPU.widen b) [⟨.eq,0,pc%L.stringEnd⟩,⟨.eq,34,pc%L.stringEnd⟩] =
      if b = 0 ∨ b = 34 then pc%L.stringEnd else pc%L.stringByte_24 := by decide +kernel
  obtain ⟨g,t,lo,run,ft,last⟩ := cur.tests test gas
  rw [select] at run
  exact ⟨g,t,lo,step.trans run,fa.trans (ft.weaken (by decide)),last⟩

private theorem scan (q : '"' ∉ cs) (close : Closing ys tail)
    (buf : Buffer stop (chars cs ++ ys) m) (pos : m.get .X4 = .ofNat 64 (address stop (chars cs ++ ys)))
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+6+8*cs.length) pc%L.stringByte m = exec g pc%L.stringEnd t ∧
      Frame m t scanRegs ∧ Cursor stop ys t := by
  induction cs generalizing m gas with
  | nil =>
    have endAt : head ys = 0 ∨ head ys = 34 := by
      rcases close with ⟨rfl,_⟩ | rfl
      · exact .inl rfl
      · exact .inr rfl
    simpa only [chars,List.map_nil,List.nil_append,List.length_nil,Nat.mul_zero,Nat.add_zero,
      ite_eq_left endAt] using check buf pos gas
  | cons c cs ih =>
    change Buffer stop (.char c :: (chars cs ++ ys)) m at buf
    have ne : c ≠ '"' := by intro e; exact q (by simp [e])
    have pass : ¬(head (.char c :: (chars cs ++ ys)) = 0 ∨
        head (.char c :: (chars cs ++ ys)) = 34) := by
      rw [head_zero buf.ok, head_cons, tag_char (b := 34) buf.ok (by decide) (by decide)]
      simpa using ne
    obtain ⟨g,a,lo,first,fa,cur⟩ := check buf pos (gas+6+8*cs.length+2)
    rw [ite_eq_right pass] at first
    obtain ⟨j,rfl⟩ : ∃ j, g = j+6+8*cs.length+2 := ⟨g-8-8*cs.length,by omega⟩
    let b := a.put .X4 (a.get .X4+1)
    have fb : Frame m b scanRegs := fa.put (by decide)
    have rest := buf.tail
    have ptr : b.get .X4 = .ofNat 64 (address stop (chars cs ++ ys)) := by
      unfold b; rw [get_put, ite_eq_left rfl, cur.toBuffer.nextPtr cur.ptr rfl]
    obtain ⟨i,t,low,run,ft,last⟩ := ih (fun h => q (List.mem_cons_of_mem _ h)) (rest.keep fb.mem) ptr j
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, first]
    execute_pc L.stringByte_24 .. L.stringByte_28
    exact ⟨i,t,by omega,run,fb.trans ft,last⟩

verify_pc L.stringEnd .. L.stringEnd_4

structure Span (m : CPU.State) (i : Nat) (bs : List UInt8) : Prop where
  start : m.get .X14 = .ofNat 64 i
  stop : m.get .X15 = .ofNat 64 (i+bs.length)
  bound : i+bs.length < 65536
  bytes : bytesAt m i bs

theorem Span.keep {i : Nat} {bs : List UInt8} (h : Span m i bs) (fr : Frame m t rs)
    (a : XReg.X14 ∉ rs := by decide) (b : XReg.X15 ∉ rs := by decide) : Span t i bs :=
  ⟨(fr.reg _ a).trans h.start,(fr.reg _ b).trans h.stop,h.bound,h.bytes.same fr.mem⟩

abbrev stringRegs : List XReg := [.X14,.X15,.X6,.X27,.X1,.X4]

theorem measureString (q : '"' ∉ cs) (close : Closing ys tail)
    (cur : Cursor stop (.char '"' :: (chars cs ++ ys)) m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+10+8*cs.length) pc%L.printString m = exec g pc%L.stringEnd_8 t ∧
      Frame m t stringRegs ∧ Cursor stop ys t ∧ t.get .X6 = .ofNat 64 cs.length ∧
      Span t (address stop (chars cs ++ ys)) (encoded (Spec.expand (chars cs))) := by
  let i := address stop (chars cs ++ ys)
  let a := (m.put .X4 (m.get .X4 + 1)).put .X14 (m.get .X4 + 1)
  have fa : Frame m a stringRegs := (Frame.refl.put (by decide)).put (by decide)
  have pos : a.get .X4 = .ofNat 64 i := by simp [a, get_put]; exact cur.toBuffer.nextPtr cur.ptr rfl
  have first : a.get .X14 = .ofNat 64 i := by simp [a, get_put]; exact cur.toBuffer.nextPtr cur.ptr rfl
  have buf := cur.toBuffer.tail
  obtain ⟨g,b,lo,run,fb,after⟩ := scan q close (buf.keep fa.mem) pos (gas+2)
  obtain ⟨j, rfl⟩ := splitGas g 2
  let t := (b.put .X15 (b.get .X4)).put .X6 (b.get .X4 - b.get .X14)
  have ft : Frame b t [.X6,.X15] := (Frame.refl.put (by decide)).put (by decide)
  have fr := (fa.trans (fb.weaken (by decide))).trans (ft.weaken (by decide))
  obtain ⟨text,_,sz⟩ := literal_bytes (buf.ok.sub (List.subset_append_left _ _))
  have dist : i + cs.length = address stop ys := by
    have low := buf.lo
    unfold i address
    rw [size_append,sz] at low ⊢
    omega
  have ptr := (fb.reg _ (by decide)).trans first
  have width : t.get .X6 = .ofNat 64 cs.length := by
    simp only [t, get_put, ite_true, after.ptr, ptr, ← dist, BitVec.ofNat_add]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have bytes := buf.bytes
  rw [show packed (chars cs ++ ys) = packed (chars cs) ++ packed ys from List.flatMap_append,
    List.append_assoc, bytesAt.append] at bytes
  rw [show gas+10+8*cs.length = gas+2+6+8*cs.length+2 by omega, text]
  execute_pc L.printString .. L.printString_4
  simp only [get_put, ite_true]
  rw [run]
  execute_pc L.stringEnd .. L.stringEnd_4
  simp only [get_put, ite_true, reduceCtorEq, ite_false, BitVec.shiftLeft_zero]
  refine ⟨j,t,by omega,rfl,fr,after.keep ft,width,(ft.reg _ (by decide)).trans ptr,?_,?_,
    bytes.1.same fr.mem⟩
  · change t.get .X15 = .ofNat 64 (i+size (chars cs))
    rw [sz,dist]; simp [t,get_put,after.ptr]
  · change i+size (chars cs) < 65536
    rw [sz,dist]; exact after.toBuffer.fits

end GWBasic.Proofs.Interactive.Entry.Flow.Printing
