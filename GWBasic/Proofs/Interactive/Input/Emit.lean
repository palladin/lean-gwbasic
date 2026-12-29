import GWBasic.Proofs.Interactive.Control.Prompt

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {m t : CPU.State} {gas budget : Nat}

verify_pc L.emitPrompt .. L.questionMark_4
verify_pc L.waitForInput .. L.waitForInput_16

abbrev emitRegs : List XReg := [.X0,.X3,.X27,.X30]

/-- X3 walks the text between quotes, stopping before X5. The
question mark is appended only for a semicolon or no explicit prompt. -/
structure Prompt (m : CPU.State) (text : String) : Prop where
  ready : ∃ (i : Nat) (bs : List UInt8) (question : Bool),
    (bs = [] ∨ 1024 ≤ i) ∧ i+bs.length < 65536 ∧ bytesAt m i bs ∧
    m.get .X3 = .ofNat 64 i ∧ m.get .X5 = .ofNat 64 (i+bs.length) ∧
    m.get .X6 = (if question then 59 else 44) ∧
    encoded text = bs ++ (if question then [63,32] else [])

variable {i : Nat} {bs : List UInt8} {text : String} {rs : List XReg}

theorem Prompt.keep (h : Prompt m text) (fr : Frame m t rs)
    (free : ∀ q ∈ [XReg.X3,.X5,.X6], q ∉ rs := by decide) : Prompt t text := by
  obtain ⟨i,bs,q,low,fit,mem,a,b,c,eq⟩ := h.ready
  exact ⟨i,bs,q,low,fit,mem.same fr.mem,(fr.reg _ (free _ (by decide))).trans a,
    (fr.reg _ (free _ (by decide))).trans b,(fr.reg _ (free _ (by decide))).trans c,eq⟩

private theorem emitBytes (mem : bytesAt m i bs) (fit : i+bs.length < 65536)
    (ptr : m.get .X3 = .ofNat 64 i) (last : m.get .X5 = .ofNat 64 (i+bs.length)) (gas : Nat) :
    ∃ t, exec (gas+2+8*bs.length) pc%L.emitPrompt m =
      output bs (exec gas pc%L.questionMark t) ∧ Frame m t emitRegs := by
  induction bs generalizing i m with
  | nil =>
    change ∃ t, exec (gas+2) pc%L.emitPrompt m = exec gas pc%L.questionMark t ∧ _
    execute_pc L.emitPrompt .. L.emitPrompt_4
    rw [ite_eq_left (by simp [compared_eq,ptr,last])]
    exact ⟨_,rfl,Frame.refl.cmp⟩
  | cons b bs ih =>
    rw [List.length_cons] at last fit ⊢
    obtain ⟨byte,tail⟩ := bytesAt.cons.mp mem
    have ne : m.get .X3 ≠ m.get .X5 := by
      rw [ptr,last,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    rw [Nat.mul_succ,← Nat.add_assoc]
    execute_pc L.emitPrompt .. L.emitPrompt_4
    rw [ite_eq_right (by simp [compared_eq]; exact ne)]
    execute_pc L.emitPrompt_8 .. L.emitPrompt_16
    let a := (((compared m .X3 (m.get .X5)).put .X27 (mask (m.get .X3))).put
      .X0 (CPU.widen (m.read (mask (m.get .X3))))).put .X30 pc%L.emitPrompt_20
    let u := a.put .X3 (a.get .X3+1)
    have fr : Frame m u emitRegs := by unfold u a; keep_registers
    have pos : u.get .X3 = .ofNat 64 (i+1) := by
      simp [u,a,get_put,get_compared,ptr,BitVec.ofNat_add]
    have ch : CPU.byte (a.get .X0) = b := by
      simp [a,get_put,ptr,small_mask (by omega : i < 65536),byte,CPU.byte,CPU.widen]
    have ret : CPU.returnPC a .X30 = pc%L.emitPrompt_20 := by
      unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl]; rfl
    obtain ⟨t,run,ft⟩ := ih (tail.same fr.mem) (by omega) pos
      (by rw [fr.reg _ (by decide),last]; congr 1; omega)
    refine ⟨t,?_,fr.trans ft⟩
    simp only [BitVec.shiftLeft_zero,get_compared,get_put,ite_true,read_put]
    change exec (gas+2+8*bs.length+3) pc%L.device_put a = _
    rw [device_put,ch,ret,show output (b::bs) (exec gas pc%L.questionMark t) =
      .impure (.writeByte b) (fun _ => output bs (exec gas pc%L.questionMark t)) from rfl]
    congr 1
    funext _
    rw [more (step%L.emitPrompt_20 _),more (step%L.emitPrompt_24 _)]
    exact run

private theorem question : Message pc%L.questionMark_8 pc%L.waitForInput [63,32] := by emit_bytes

theorem emit (h : Prompt m text) (lo : budget+590000 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.emitPrompt m =
      output (encoded text) (exec g pc%L.waitForInput t) ∧ Frame m t emitRegs := by
  obtain ⟨i,bs,q,low,fit,mem,ptr,last,mark,eq⟩ := h.ready
  obtain ⟨k,rfl⟩ : ∃ k, gas = k+8+2+8*bs.length := ⟨gas-(10+8*bs.length),by omega⟩
  obtain ⟨t,run,fr⟩ := emitBytes mem fit ptr last (k+8)
  simp only [output_append,eq]
  rw [run,more (step%L.questionMark _),more (step%L.questionMark_4 _),compared_eq,
    fr.reg _ (by decide),mark]
  cases q with
  | false =>
    rw [ite_eq_left (by decide)]
    exact ⟨k+6,_,by omega,rfl,fr.cmp⟩
  | true =>
    rw [ite_eq_right (by decide)]
    obtain ⟨u,keep,out⟩ := question.frame (compared t .X6 44) k
    exact ⟨k,u,by omega,congrArg (output bs) out,fr.cmp.trans (keep.weaken (by decide))⟩

theorem waitForInput (m : CPU.State) (gas : Nat) :
    ∃ t, exec (gas+7) pc%L.waitForInput m =
      .pure (.next (Model.State.input ⟨.editing,[]⟩ t)) ∧
      t.mem = (m.write 876 1).mem ∧ t.get .X9 = m.get .X9 ∧ t.get .X11 = m.get .X11 := by
  execute_pc L.waitForInput .. L.waitForInput_16
  rw [exec,accept]
  simp only [get_put,ite_true,show mask 876 = 876 from rfl,show CPU.byte 1 = 1 from rfl]
  have loc (pc : Int64) (a : CPU.State) (r : XReg) : (located pc a).get r = a.get r := rfl
  refine ⟨_,rfl,rfl,?_,?_⟩ <;> simp [loc,get_put,get_write]

end GWBasic.Proofs.Interactive.Entry.Flow.Input
