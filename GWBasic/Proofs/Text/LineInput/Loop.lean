import GWBasic.Proofs.Text.LineInput.Byte

/-! The loop stops on a zero byte or at the BASIC line limit. Either exit leaves X20 equal to the exact answer length. -/

namespace GWBasic.Proofs.Text.LineInput

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
open Interactive.Entry (Writes get_write read_put)
open Expression.Temps (At)
variable {line : List UInt8} {flag : UInt8} {v : CPU.State} {y : MachineState}
open ImageIndex (code poll linked)
open Expression.Symbols
open Interactive.Entry.Flow (packed head size splitArgs split_spaces space_free)
open Expression (args rest budget)
open Evaluation (Focus)
open Spec.Session (perform lift)
open Spec (Symbol Binding)
open Interactive.Entry.Store.Extended (CodeOK)
variable {sym : Symbol} {ix : List Nat} {row : Binding} {pos addr : Nat} {prompt : String}
open Entry.Flow.Assignment (regs)
open Entry (byte_widen)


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
