import GWBasic.Proofs.Interactive.Input.Row
import GWBasic.Proofs.Interactive.Control.Resume

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64

variable {m t : CPU.State} {i : Nat} {xs : List UInt8} {b : UInt8}

verify_pc L.answerLine .. L.answerLine_24

variable {a u : CPU.State}

/-- Between the editor and decoding the answer, only page zero and
the answer buffer may change. The flag at 876 has been cleared. -/
structure Intact (a m : CPU.State) : Prop where
  bytes : ∀ {i bs}, bytesAt a i bs → 256 ≤ i → i + bs.length ≤ 63240 → bytesAt m i bs
  current : m.get .X9 = a.get .X9
  limit : m.get .X11 = a.get .X11

theorem Intact.trans (h : Intact a m) (k : Intact m t) : Intact a t :=
  ⟨fun buf lo hi => k.bytes (h.bytes buf lo hi) lo hi,
    k.current.trans h.current,k.limit.trans h.limit⟩

theorem Keeps.intact (h : Keeps m t) : Intact m t :=
  ⟨fun buf lo hi => h.bytes buf lo (by omega),h.regs _ (by decide),h.regs _ (by decide)⟩

theorem Intact.buffer {stop : Nat} {code : Spec.Code} (h : Intact a m)
    (buf : Buffer stop code a) : Buffer stop code m := by
  exact buf.preserve fun bytes lo hi => h.bytes bytes (by omega) hi

theorem Intact.stored {w : Spec.Workspace} (h : Intact a m) (work : Stored w a) : Stored w m := by
  refine ⟨work.capacity,h.current.trans work.current,by rw [h.limit]; exact work.limit,
    h.bytes work.listing (by decide) ?_,h.bytes work.idle (by decide) (by decide),work.typed,?_⟩
  · rw [program_size]; have := work.capacity; omega
  intro i kind
  apply h.bytes (work.values i kind)
  · cases kind <;> simp [slot] <;> omega
  have typed := work.typed i kind
  cases eq : scalar w i kind <;> rw [eq] at typed <;> cases typed <;>
    simp [slot,valueBytes,littleEndian,Spec.Value.kind] <;> omega

private theorem clearFlag (flag : m.mem = (a.write 876 1).mem) (idle : bytesAt a 876 [0])
    (curr : m.get .X9 = a.get .X9) (endPtr : m.get .X11 = a.get .X11) (ok : LineOK xs) :
    Intact a ((CPU.submit m xs).write 876 0) := by
  refine ⟨?_,by rw [get_write,submit_get,curr],by rw [get_write,submit_get,endPtr]⟩
  intro i bs buf lo hi j bound
  rw [← buf j bound]
  by_cases pos : i+j = 876
  · rw [pos,(bytesAt.cons.mp idle).1]
    simp [CPU.State.read,CPU.State.write]
  rw [show (876 : Word) = 876#64 by rfl,write_other _ (a := 876) (by decide) (by omega) (by omega),submit_preserves _ ok _ (by omega) (by omega)]
  have same : m.read (.ofNat 64 (i+j)) = (a.write 876 1).read (.ofNat 64 (i+j)) := by
    rw [CPU.State.read,flag]; rfl
  rw [same,show (876 : Word) = 876#64 by rfl,write_other a (a := 876) (by decide) (by omega) (by omega)]

private theorem start (flag : bytesAt m 876 [1]) (line : bytesAt m 0 (xs ++ [0]))
    (ok : LineOK xs) (gas : Nat) :
    ∃ t, exec (gas+14) pc%L.Lsubmit m = exec gas pc%L.answerChar t ∧
      Frame (m.write 876 0) t [.X0,.X2,.X3,.X6,.X13,.X27] ∧
      t.get .X13 = 0 ∧ Filtering .start 0 xs [] t := by
  let a := compared (((m.put .X0 876).put .X27 876).put .X0 1) .X0 0
  let b := (((a.put .X0 876).put .X27 876).put .X0 0).write 876 0
  let t := (((b.put .X13 0).put .X2 0).put .X3 0).put .X6 0
  have bound : xs.length ≤ 255 := ok.bound
  have mem := line.write (b := 0) (by simp; omega) (by decide : 876 < 65536) (.inr (by simp; omega))
  refine ⟨t,?_,?_,?_,⟨by omega,Nat.le_refl _,mem.same rfl,bytesAt.nil,?_,?_,?_⟩⟩
  · rw [more (step%L.Lsubmit _)]
    execute_pc L.submitLine .. L.submitLine_16
    simp only [get_put,ite_true,reduceCtorEq,ite_false,read_put,show mask 876 = 876 from rfl,
      show m.read 876 = 1 from (bytesAt.cons.mp flag).1,compared_eq,show CPU.widen 1 = 1 from rfl]
    rw [ite_eq_left (by decide)]
    execute_pc L.answerLine .. L.answerLine_24
    rw [more (step%L.fieldStart _)]
    simp only [get_put,ite_true,reduceCtorEq,ite_false,show mask 876 = 876 from rfl]
    rfl
  · refine ⟨rfl,?_⟩
    intro q free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp [t,b,a,get_put,get_write,get_compared,Ne.symm free.1,Ne.symm free.2.1,
      Ne.symm free.2.2.1,Ne.symm free.2.2.2.1,Ne.symm free.2.2.2.2.1,Ne.symm free.2.2.2.2.2]
  all_goals simp [t,get_put,modeByte]

theorem submit (flag : m.mem = (a.write 876 1).mem) (idle : bytesAt a 876 [0])
    (curr : m.get .X9 = a.get .X9) (endPtr : m.get .X11 = a.get .X11)
    (ok : LineOK xs) (gas : Nat) :
    ∃ t, exec (gas+14) pc%L.Lsubmit (CPU.submit m xs) = exec gas pc%L.answerChar t ∧
      Intact a t ∧ t.get .X13 = 0 ∧ Filtering .start 0 xs [] t := by
  have bit : bytesAt m 876 [1] := by
    apply bytesAt.same _ flag
    rw [bytesAt.cons]
    exact ⟨by simp [CPU.State.read,CPU.State.write],bytesAt.nil⟩
  obtain ⟨t,run,fr,col,scan⟩ := start (preserve_bytes ok bit (by decide) (by decide)) (input_bytes _ ok m) ok gas
  have kept := clearFlag flag idle curr endPtr ok
  exact ⟨t,run,⟨fun buf lo hi => (kept.bytes buf lo hi).same fr.mem,
    (fr.reg _ (by decide)).trans kept.current,(fr.reg _ (by decide)).trans kept.limit⟩,col,scan⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Input
