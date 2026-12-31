import GWBasic.Proofs.Text.Assignment.Copy
import GWBasic.Proofs.Text.Assignment.Start
import GWBasic.Proofs.Text.Expression.Symbols.Load

namespace GWBasic.Proofs.Text.LineInput

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put compared compared_ge Writes)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment)
open Expression.Temps (At)
open Expression.Symbols
open Expression (rest)
open Entry.Flow.Assignment (regs)
open Entry (byte_widen)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {dst : Int64}
  {gas n i a last : Nat} {b : UInt8} {q : Word} {r : Fragment} {bs : List UInt8} {reg : XReg}
  {line : List UInt8} {v : CPU.State} {pos addr : Nat}

/-! The bounded LINE INPUT copy reads page zero and stores the first character at offset one of the selected string. -/

verify_text L.lineByte_8 .. L.lineByte_8
verify_text L.lineByte_16 .. L.lineByte_20

def readPC (i : Nat) : Int64 := if i < 255 then textpc%L.lineByte else textpc%L.lineReady

theorem read (h : At n textpc%L.lineByte s m) (idx : s.get .X20 = .ofNat 64 i)
    (lt : i < 255) (byte : s.read (.ofNat 64 i) = b) (gas : Nat) :
    ∃ a, At n (if b = 0 then textpc%L.lineReady else textpc%L.lineByte_8) (s.put .X0 (CPU.widen b)) a ∧
      CPU.PreservesUpper m.data a.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none a) := by
  have addr : s.get .X25 + s.get .X20 = .ofNat 64 i := by
    rw [show s.get .X25 = 0#64 from h.rep.safe.base,BitVec.zero_add,idx]
  obtain ⟨a,ha,ka,ea⟩ := lowLoad (reg:=.X0) h addr (by omega) byte (gas+1)
  obtain ⟨c,hc,kc,ec⟩ := ha.branch false .X0 "lineReady" textpc%L.lineReady gas
  have test : Control.ZeroBranch.take false ((s.put .X0 (CPU.widen b)).get .X0) = true ↔ b = 0 := by
    rw [get_put,ite_eq_left rfl]
    exact (by decide +kernel : ∀ b : UInt8, Control.ZeroBranch.take false (CPU.widen b) = true ↔ b = 0) b
  simp only [test] at hc
  exact ⟨_,hc,ka.trans kc,ea.trans ec⟩

theorem write (h : At n textpc%L.lineByte_8 s m)
    (dst : s.get .X19 = .ofNat 64 pos) (idx : s.get .X20 = .ofNat 64 i)
    (lt : i < 255) (fit : pos+256 ≤ 65536) (byte : CPU.byte (s.get .X0) = b) (gas : Nat) :
    ∃ t u, Writes s t (pos+1+i) [b] regs ∧ At n (readPC (i+1)) t u ∧
      t.get .X19 = .ofNat 64 pos ∧ t.get .X20 = .ofNat 64 (i+1) ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let q := s.put .X20 (s.get .X20 + 1)
  have f : Frame s q [.X20] := Frame.refl.put (by decide)
  have ptr := (f.reg _ (by decide : XReg.X19 ∉ [XReg.X20])).trans dst
  have index : q.get .X20 = .ofNat 64 (i+1) := by rw [get_put,ite_eq_left rfl,idx,BitVec.ofNat_add];rfl
  have addr : q.get .X19 + q.get .X20 = .ofNat 64 (pos+1+i) := by
    rw [ptr,index,show pos+1+i = pos+(i+1) by omega,←BitVec.ofNat_add]
  obtain ⟨a,ha,ka,ea⟩ := h.step (textstep%L.lineByte_8 _) (gas+3)
  obtain ⟨c,hc,kc,ec⟩ := Heap.indexed (reg:=.X0) (b:=b) ha addr (by omega) (by rw [f.reg _ (by decide),byte]) (gas+2)
  let r := q.write (.ofNat 64 (pos+1+i)) b
  obtain ⟨d,hd,kd,ed⟩ := hc.step (textstep%L.lineByte_16 r) (gas+1)
  obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.lineByte_20 (compared r .X20 255)) gas
  have test : (!(compared r .X20 255).ge) = true ↔ i+1 < 255 := by
    rw [compared_ge,show r.get .X20 = .ofNat 64 (i+1) from index]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.le_def,BitVec.toNat_ofNat]
    change (¬ 255 ≤ (i+1)%2^64) ↔ _
    omega
  simp only [test] at he
  exact ⟨_,_,((Writes.byte b).before (f.weaken (by decide : [XReg.X20] ⊆ regs))).after Frame.refl.cmp,
    he,ptr,index,ka.trans (kc.trans (kd.trans ke)),ea.trans (ec.trans (ed.trans ee))⟩

/-! The loop stops on a zero byte or at the BASIC line limit. Either exit leaves X20 equal to the exact answer length. -/

theorem loop (h : At n (readPC i) s m) (src : bytesAt s i (line++[0]))
    (dst : s.get .X19 = .ofNat 64 pos) (idx : s.get .X20 = .ofNat 64 i)
    (lo : 1024 ≤ pos) (fit : pos+256 ≤ 65536) (bound : i+line.length ≤ 255)
    (printable : ∀ b ∈ line, 32 ≤ b.toNat ∧ b.toNat ≤ 126) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Writes s t (pos+1+i) line regs ∧ At n textpc%L.lineReady t u ∧
      t.get .X19 = .ofNat 64 pos ∧ t.get .X20 = .ofNat 64 (i+line.length) ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+6*line.length+2) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction line generalizing s m i with
  | nil =>
    by_cases small : i < 255
    · rw [readPC,ite_eq_left small] at h
      obtain ⟨a,ha,ka,ea⟩ := read h idx small (bytesAt.cons.mp src).1 gas
      rw [ite_eq_left rfl] at ha
      have fr : Frame s (s.put .X0 (CPU.widen 0)) regs := Frame.refl.put (by decide)
      exact ⟨gas,_,_,Nat.le_refl _,.nil fr,ha,by simp [get_put,dst],
        by simp [get_put,idx],ka,ea⟩
    rw [readPC,ite_eq_right small] at h
    exact ⟨_,_,_,Nat.le_add_right gas 2,.nil .refl,h,dst,idx,.refl _,rfl⟩
  | cons b bs ih =>
    rw [List.length_cons] at bound ⊢
    have small : i < 255 := by omega
    rw [readPC,ite_eq_left small] at h
    have nz : b ≠ 0 := by
      have := (printable b (by simp)).1
      intro e;rw [e] at this;contradiction
    obtain ⟨value,tail⟩ := bytesAt.cons.mp src
    let k := gas+6*bs.length+2
    obtain ⟨a,ha,ka,ea⟩ := read h idx small value (k+4)
    rw [ite_eq_right nz] at ha
    have fr : Frame s (s.put .X0 (CPU.widen b)) [.X0] := Frame.refl.put (by decide)
    obtain ⟨q,c,wr,hc,ptr,next,kc,ec⟩ := write ha ((fr.reg _ (by decide)).trans dst)
      ((fr.reg _ (by decide)).trans idx) small fit (by rw [get_put,ite_eq_left rfl,byte_widen]) k
    have first := wr.before (fr.weaken (by decide))
    have rest := first.preserve (by simp;omega) tail (by simp;omega) (.inl (by simp;omega))
    obtain ⟨g,t,u,left,more,last,target,final,ke,ee⟩ :=
      ih hc rest ptr next (by omega) (fun v mem => printable v (List.mem_cons_of_mem _ mem))
    rw [show pos+1+(i+1) = pos+1+i+[b].length by simp;omega] at more
    rw [show i+(bs.length+1) = i+1+bs.length by omega,show gas+6*(bs.length+1)+2 = k+4+2 by unfold k;omega]
    exact ⟨g,t,u,left,first.join more,last,target,final,ka.trans (kc.trans ke),ea.trans (ec.trans ee)⟩

/-- The stores run in the opposite order to the logical representation.
Commuting the length byte past the characters gives the same memory. -/
theorem prepend (wr : Writes s t (pos+1) line regs) (fit : pos+1+line.length ≤ 65536)
    (b : UInt8) : Writes s (t.write (.ofNat 64 pos) b) pos (b::line) regs := by
  suffices eq : (Entry.fill s.mem (pos+1) line).insert (mask (.ofNat 64 pos)) b =
      Entry.fill (s.mem.insert (mask (.ofNat 64 pos)) b) (pos+1) line by
    exact ⟨by rw [CPU.State.write];dsimp only;rw [wr.mem];exact eq,wr.reg⟩
  generalize hs : s.mem = mem
  clear wr hs
  suffices aux : ∀ a, pos < a → a+line.length ≤ 65536 →
      (Entry.fill mem a line).insert (mask (.ofNat 64 pos)) b =
      Entry.fill (mem.insert (mask (.ofNat 64 pos)) b) a line from aux _ (by omega) fit
  clear fit
  induction line generalizing mem with
  | nil => intros;rfl
  | cons c cs ih =>
    intro a lt hi
    rw [List.length_cons] at hi
    rw [Entry.fill,Entry.fill,ih _ _ (by omega) (by omega)]
    have ne : BitVec.ofNat 64 a ≠ .ofNat 64 pos := by
      rw [ne_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
    congr 1
    apply Std.ExtHashMap.ext_getElem?
    intro k
    rw [small_mask (by omega),small_mask (by omega)]
    simp only [Std.ExtHashMap.getElem?_insert,beq_iff_eq]
    split <;> split <;> first | rfl | solve | subst k;contradiction

end GWBasic.Proofs.Text.LineInput
