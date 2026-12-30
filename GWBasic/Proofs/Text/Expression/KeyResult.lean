import GWBasic.Proofs.Text.Expression.KeyByte

/-! Synchronize the entire INKEY$ request. Closure restores SP and
exits. All other replies return through atomReady, including NUL. -/

namespace GWBasic.Proofs.Text.Expression.Temps

open Core AArch64 Interactive
open Interactive.Entry (located)
open Kraken.AArch64 (MachineData MachineState XReg)
open High (Mapped HasByte writeByte)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e f : MachineData}
  {i p q : Word} {n a gas : Nat} {b : UInt8} {pc dst : Int64}

open Interactive.Entry (Frame get_put compared compared_ge)
open ImageIndex (pollPC)

open Interactive.Entry (compared_eq)

def branch (v : Word) : Int64 :=
  if v = 257 then textpc%L.inputClosed else textpc%L.keyFunction_28

theorem decideReply (h : At n textpc%L.keyFunction_20 s m) (gas : Nat) :
    ∃ t u, Frame s t [] ∧ At n (branch (s.get .X0)) t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := compared s .X0 257
  have cmp : t.equal = true ↔ s.get .X0 = 257 := by unfold t;rw [compared_eq,beq_iff_eq]
  obtain ⟨b,h1,k1,x1⟩ := h.step (textstep%L.keyFunction_20 s) (gas+1)
  obtain ⟨c,h2,k2,x2⟩ := h1.step (textstep%L.keyFunction_24 t) gas
  simp only [cmp] at h2
  exact ⟨t,c,Frame.refl.cmp,h2,k1.trans k2,x1.trans x2⟩

def reply (r : Option UInt8) : Poll :=
  match r with
  | none => .idle
  | some b => .byte b

theorem supplied_val (s : CPU.State) (r : Poll) :
    (supplied s r).get .X0 = (pollValue r).toBitVec := by simp [supplied,get_put]

theorem before (h : At n textpc%L.keyFunction_16 s m) (r : Poll) (gas : Nat) :
    ∃ t u, Frame s t [.X30,.X0] ∧ At n (branch (pollValue r).toBitVec) t u ∧
      t.get .X0 = (pollValue r).toBitVec ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none (resumed m r)) =
        Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,fr,keep⟩ := supply h r
  obtain ⟨t,u,fr',after,k,same⟩ := decideReply a gas
  rw [supplied_val] at after
  exact ⟨t,u,fr.trans (fr'.weaken (by decide)),after,
    (fr'.reg _ (by decide)).trans (supplied_val ..),keep.trans k,same⟩

theorem poll (h : At n textpc%L.keyFunction_16 s m) (small : n < 256)
    (slot : Mem.loadBytes m.data.dmem 65936 8 = some ((262144 : Word).toBytes 8)) (gas : Nat) :
    ∃ k : Poll → Cycle State,
      Console.cycle .terminal (gas+22) (.running none m) = .impure .pollKey k ∧
      k .closed = .pure (.done (.ok ())) ∧
      ∀ r, ∃ t u, Frame s t keyRegs ∧ At (n+1) textpc%L.atomReady t u ∧ Key n r t u.data ∧
        Kept n m.data u.data ∧ k (reply r) =
          Console.cycle .terminal (gas+(18-keyCost r)) (.running none u) := by
  refine ⟨_,request h (gas+20),?_,?_⟩
  · obtain ⟨t,u,_,err,_,keep,same⟩ := before h .closed (gas+18)
    exact same.trans (closed err ((keep.memory _ _ (by decide) (by decide)).trans slot) (gas+14))
  · intro r
    obtain ⟨t,u,fr,yes,val,keep,same⟩ := before h (reply r) (gas+18)
    have ready : branch (pollValue (reply r)).toBitVec = textpc%L.keyFunction_28 := by
      cases r with
      | none => rfl
      | some b => exact (by decide +kernel : ∀ b : UInt8,
          branch (pollValue (reply (some b))).toBitVec = textpc%L.keyFunction_28) b
    rw [ready] at yes
    have value : t.get .X0 = fieldValue r := by rw [val];cases r <;> rfl
    obtain ⟨v,z,fr',done,key,k,path⟩ := make r yes small value (gas+(18-keyCost r))
    rw [show gas + (18-keyCost r) + keyCost r = gas + 18 by cases r <;> rfl] at path
    exact ⟨v,z,(fr.weaken (by decide)).trans fr',done,key,(Kept.upper keep).trans k,same.trans path⟩

end GWBasic.Proofs.Text.Expression.Temps
