import GWBasic.Proofs.Interactive.Input.Classify

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {m t : CPU.State} {i : Nat} {xs out : List UInt8} {b : UInt8}

variable {q : Mode} {a : Action} {rs : List XReg} {u : CPU.State}

/-- The in-place filter writes only the editor's page. In particular
the GOSUB stack begins just beyond the final possible terminator. -/
structure Keeps (m t : CPU.State) : Prop where
  bytes : ∀ {i bs}, bytesAt m i bs → 256 ≤ i → i + bs.length ≤ 65536 → bytesAt t i bs
  regs : ∀ r ∈ [XReg.X9,.X11,.X13,.X24], t.get r = m.get r

theorem Keeps.trans (h : Keeps m t) (after : Keeps t u) : Keeps m u :=
  ⟨fun buf lo hi => after.bytes (h.bytes buf lo hi) lo hi,
   fun r hr => (after.regs r hr).trans (h.regs r hr)⟩

theorem Keeps.frame (fr : Frame m t rs)
    (free : ∀ r ∈ [XReg.X9,.X11,.X13,.X24], r ∉ rs := by decide) : Keeps m t :=
  ⟨fun buf _ _ => buf.same fr.mem,fun r h => fr.reg r (free _ h)⟩

theorem Keeps.write (m : CPU.State) (fit : i < 256) (b : UInt8) :
    Keeps m (m.write (.ofNat 64 i) b) :=
  ⟨fun buf lo hi => buf.write hi (by omega) (.inl (by omega)),fun _ _ => rfl⟩

structure Filtering (q : Mode) (i : Nat) (xs out : List UInt8) (m : CPU.State) : Prop where
  length : i + xs.length ≤ 255
  compact : out.length ≤ i
  input : bytesAt m i (xs ++ [0])
  staged : bytesAt m 0 out
  source : m.get .X2 = .ofNat 64 i
  dest : m.get .X3 = .ofNat 64 out.length
  mode : m.get .X6 = modeByte q

abbrev fetchRegs : List XReg := [.X27,.X1,.X2]

both_images

verify_pc L.fieldSuffix .. L.answerEnd_20
verify_pc L.fieldStart

theorem fetchChar (h : Filtering q i xs out m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+21) pc%L.answerChar m =
      exec g (if xs.headD 0 = 0 then pc%L.answerEnd else actionPC (action q (xs.headD 0))) t ∧
      Frame m t fetchRegs ∧ t.get .X1 = CPU.widen (xs.headD 0) ∧ t.get .X2 = .ofNat 64 (i+1) := by
  have fit := h.length
  have val : m.read (.ofNat 64 i) = xs.headD 0 := by
    have mem := h.input
    cases xs with
    | nil => exact (bytesAt.cons.mp mem).1
    | cons _ _ => exact (bytesAt.cons.mp mem).1
  let a := ((m.put .X27 (.ofNat 64 i)).put .X1 (CPU.widen (xs.headD 0))).put .X2 (.ofNat 64 (i+1))
  have fr : Frame m a fetchRegs := by unfold a; keep_registers
  have byte : a.get .X1 = CPU.widen (xs.headD 0) := by simp [a,get_put]
  obtain ⟨g,t,left,run,ft⟩ := classify q byte ((fr.reg _ (by decide)).trans h.mode) gas
  input_pc L.answerChar .. L.answerChar_8
  simp only [get_put,ite_true,reduceCtorEq,ite_false,read_put,h.source,small_mask (by omega : i < 65536),
    val,show (1 : Word) = 1#64 from rfl,← BitVec.ofNat_add]
  exact ⟨g,t,left,run,fr.trans (ft.weaken (by decide)),(ft.reg _ (by decide)).trans byte,
    (ft.reg _ (by decide)).trans (by simp [a,get_put])⟩

end_images

def nextMode (q : Mode) : Action → Mode
  | .comma => .start
  | .suffix => .done
  | .point => .point
  | _ => q

def extend (out : List UInt8) (b : UInt8) (a : Action) :=
  if a = .skip then out else out ++ [b]

private def writeByte (m : CPU.State) (i : Nat) (b : UInt8) :=
  ((m.put .X27 (.ofNat 64 i)).write (.ofNat 64 i) b).put .X3 (.ofNat 64 (i+1))

private theorem outputByte {q' : Mode} (st : Filtering q i (b :: xs) out m)
    (mem : t.mem = m.mem) (source : t.get .X2 = .ofNat 64 (i+1))
    (mode : t.get .X6 = modeByte q') :
    Filtering q' (i+1) xs (out ++ [b]) (writeByte t out.length b) := by
  have len := st.length
  rw [List.length_cons] at len
  have le := st.compact
  have unread := (bytesAt.cons.mp st.input).2
  have read := (unread.same mem).write (b := b) (by simp; omega)
    (by omega : out.length < 65536) (.inl (by omega))
  have wrote := (st.staged.same mem).push (by omega) b
  rw [Nat.zero_add] at wrote
  refine ⟨by omega,by simp; omega,read.same rfl,wrote.same rfl,?_,?_,?_⟩ <;>
    simp [writeByte,get_put,get_write,source,mode]

private theorem keepsByte (t : CPU.State) (fit : i < 256) (b : UInt8) :
    Keeps t (writeByte t i b) := by
  have fr : Frame t (t.put .X27 (.ofNat 64 i)) [.X27] := Frame.refl.put (by decide)
  exact ((Keeps.frame fr).trans (Keeps.write _ fit b)).trans
    (Keeps.frame (rs := [.X3]) (Frame.refl.put (by decide)))

both_images

theorem advance (st : Filtering q i (b :: xs) out m)
    (fr : Frame m t fetchRegs) (val : t.get .X1 = CPU.widen b) (src : t.get .X2 = .ofNat 64 (i+1))
    (ok : a ≠ .reject) (gas : Nat) :
    ∃ g u, gas ≤ g ∧ exec (gas+6) (actionPC a) t = exec g pc%L.answerChar u ∧
      Keeps m u ∧ Filtering (nextMode q a) (i+1) xs (extend out b a) u := by
  have len := st.length
  rw [List.length_cons] at len
  have le := st.compact
  have dest := (fr.reg .X3 (by decide)).trans st.dest
  have mode := (fr.reg .X6 (by decide)).trans st.mode
  have fit : out.length < 256 := by omega
  have maskOk := small_mask (by omega : out.length < 65536)
  have stash (v : Word) : Frame t (t.put .X6 v) [.X6] := Frame.refl.put (by decide)
  have keep := Keeps.frame fr
  cases a with
  | reject => contradiction
  | skip =>
    exact ⟨_,t,by omega,rfl,keep,by
      rw [extend,ite_eq_left rfl]
      exact ⟨by omega,by omega,((bytesAt.cons.mp st.input).2).same fr.mem,st.staged.same fr.mem,
        src,dest,mode⟩⟩
  | copy =>
    rw [actionPC]
    input_pc L.keepAnswer .. L.keepAnswer_12
    simp only [get_put,get_write,ite_true,reduceCtorEq,ite_false,dest,val,byte_widen,maskOk,
      show (1 : Word) = 1#64 from rfl,← BitVec.ofNat_add]
    exact ⟨_,_,by omega,rfl,keep.trans (keepsByte t fit b),outputByte st fr.mem src mode⟩
  | suffix =>
    rw [actionPC]
    input_pc L.fieldSuffix .. L.keepAnswer_12
    simp only [get_put,get_write,ite_true,reduceCtorEq,ite_false,dest,val,byte_widen,maskOk,
      show (1 : Word) = 1#64 from rfl,← BitVec.ofNat_add]
    exact ⟨_,_,by omega,rfl,(keep.trans (Keeps.frame (stash 2))).trans (keepsByte _ fit b),
      outputByte (q' := .done) st fr.mem ((stash 2).reg _ (by decide) |>.trans src) (by simp [get_put,modeByte])⟩
  | point =>
    rw [actionPC]
    input_pc L.answerChar_84 .. L.answerChar_88
    input_pc L.keepAnswer .. L.keepAnswer_12
    simp only [get_put,get_write,ite_true,reduceCtorEq,ite_false,dest,val,byte_widen,maskOk,
      show (1 : Word) = 1#64 from rfl,← BitVec.ofNat_add]
    exact ⟨_,_,by omega,rfl,(keep.trans (Keeps.frame (stash 1))).trans (keepsByte _ fit b),
      outputByte (q' := .point) st fr.mem ((stash 1).reg _ (by decide) |>.trans src) (by simp [get_put,modeByte])⟩
  | comma =>
    rw [actionPC]
    input_pc L.fieldComma .. L.fieldComma_12
    rw [more (step%L.fieldStart _)]
    simp only [get_put,get_write,ite_true,reduceCtorEq,ite_false,dest,val,byte_widen,maskOk,
      show (1 : Word) = 1#64 from rfl,← BitVec.ofNat_add]
    let u := writeByte t out.length b
    have result : Filtering q _ _ _ u := outputByte st fr.mem src mode
    have set : Frame u (u.put .X6 0) [.X6] := Frame.refl.put (by decide)
    exact ⟨_,_,by omega,rfl,(keep.trans (keepsByte _ fit b)).trans (Keeps.frame set),
      ⟨result.length,result.compact,result.input.same set.mem,result.staged.same set.mem,
       (set.reg _ (by decide)).trans result.source,(set.reg _ (by decide)).trans result.dest,
       by simp [get_put,nextMode,modeByte]⟩⟩

end_images

end GWBasic.Proofs.Interactive.Entry.Flow.Input
