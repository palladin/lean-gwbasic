import GWBasic.Proofs.Interactive.Input.Names

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code spaces targets Variable)
open Packed
open Expression (nextRegs)
open Assignment (name)

variable {m : CPU.State} {gas stop budget : Nat} {xs ys tail : Code} {names : List Variable}
  {endAt : Nat}

verify_pc L.inputField .. L.inputField_36

structure PairAt (stop endAt : Nat) (xs ys : Code) (m : CPU.State) : Prop where
  program : Buffer stop xs m
  data : Reply endAt ys m
  target : m.get .X3 = .ofNat 64 (address stop xs)
  field : m.get .X4 = .ofNat 64 (address endAt ys)

abbrev pairRegs := XReg.X2 :: .X3 :: fieldRegs

theorem skipCall {cap : Nat} (h : Buffer stop xs m cap)
    (ptr : m.get .X4 = .ofNat 64 (address stop xs)) (pc : Int64) (gas : Nat) :
    ∃ t, exec (gas+5+leading (packed xs)*5) pc%L.skipSpace (m.put .X30 pc.toUInt64.toBitVec) =
      exec gas pc t ∧ Frame m t nextRegs ∧ Cursor stop (spaces xs) t cap := by
  have link : Frame m (m.put .X30 pc.toUInt64.toBitVec) [.X30] := Frame.refl.put (by decide)
  obtain ⟨t,run,fr,cur⟩ := Expression.skip (h.keep link.mem) ((link.reg _ (by decide)).trans ptr) gas
  rw [show CPU.returnPC (m.put .X30 pc.toUInt64.toBitVec) .X30 = pc by
    unfold CPU.returnPC; rw [get_put,ite_eq_left rfl]] at run
  exact ⟨t,run,(link.weaken (by decide)).trans (fr.weaken (by decide)),cur⟩

private theorem targetName (h : PairAt stop endAt xs ys m) (src : Reach xs)
    (targets : Names xs tail names) (lo : budget+6*size xs+34 ≤ gas) :
    ∃ g t ds i kind rest, budget + 6*size ds ≤ g ∧
      exec gas pc%L.inputField m = exec g pc%L.inputField_20 t ∧
      Frame m t pairRegs ∧ Cursor stop ds t ∧ Reach ds ∧ weight ds < weight xs ∧
      names = name i kind :: rest ∧ Remaining tail ds rest ∧
      t.get .X19 = .ofNat 64 (slot i kind) ∧ t.get .X3 = .ofNat 64 (address endAt ys) := by
  have leadingCost := leading_size h.program.ok
  obtain ⟨j,rfl⟩ : ∃ j, gas = j+1+5+leading (packed xs)*5+4 :=
    ⟨gas-(10+leading (packed xs)*5),by omega⟩
  let a := ((m.put .X0 (m.get .X4)).put .X4 (m.get .X3)).put .X3 (m.get .X4)
  have fa : Frame m a [.X0,.X4,.X3] := by unfold a; keep_registers
  obtain ⟨b,first,fb,cur⟩ := skipCall (h.program.keep fa.mem)
    (by simp [a,get_put,h.target]) pc%L.inputField_16 (j+1)
  obtain ⟨g,t,ds,i,kind,rest,left,step,ft,c,shape,lt,eq,r,ptr⟩ := readName cur src targets
    pc%L.inputField_20 (by omega : budget+6*size (spaces xs)+24 ≤ j)
  change exec _ _ (a.put .X30 pc%L.inputField_16) = _ at first
  change exec j _ (b.put .X30 pc%L.inputField_20) = _ at step
  refine ⟨g,t,ds,i,kind,rest,left,?_,((fa.weaken (by decide)).trans
    (fb.weaken (by decide))).trans (ft.weaken (by decide)),c,shape,lt,eq,r,ptr,?_⟩
  · execute_pc L.inputField .. L.inputField_12
    simp only [get_put,ite_true,reduceCtorEq,ite_false]
    rw [first,more (step%L.inputField_16 _),step]
  rw [ft.reg _ (by decide),fb.reg _ (by decide)]
  simp [a,get_put,h.field]

theorem pair (h : PairAt stop endAt xs ys m) (src : Reach xs) (targets : Names xs tail names)
    (pass : passId m) (lo : budget+6*size xs+cost ys+520 ≤ gas) :
    ∃ t ds i kind rest, Frame m t pairRegs ∧ Buffer stop ds t ∧ Reach ds ∧ weight ds < weight xs ∧
      names = name i kind :: rest ∧ Remaining tail ds rest ∧
      t.get .X2 = .ofNat 64 (slot i kind) ∧ t.get .X3 = .ofNat 64 (address stop ds) ∧
      Reading (budget+6*size ds) endAt t (Spec.field ys) (exec gas pc%L.inputField m) := by
  obtain ⟨g,b,ds,i,kind,rest,left,run,fr,cur,shape,lt,eq,r,ptr,addr⟩ :=
    targetName h src targets (by omega : budget+cost ys+486+6*size xs+34 ≤ gas)
  have ch := charge h.data.ok
  obtain ⟨k,rfl⟩ : ∃ k, g = k+5+leading (packed ys)*5+5 :=
    ⟨g-(10+leading (packed ys)*5),by omega⟩
  let a := (((b.put .X2 (b.get .X19)).put .X0 (b.get .X4)).put .X4 (b.get .X3)).put .X3 (b.get .X4)
  have fa : Frame b a [.X2,.X0,.X4,.X3] := by unfold a; keep_registers
  obtain ⟨t,step,ft,atField⟩ := skipCall (h.data.keep (fa.mem.trans fr.mem))
    (by simp [a,get_put,addr]) pc%L.inputField_40 k
  change exec _ _ (a.put .X30 pc%L.inputField_40) = _ at step
  have all := (fr.trans (fa.weaken (by decide))).trans (ft.weaken (by decide))
  refine ⟨t,ds,i,kind,rest,all,cur.toBuffer.keep (ft.mem.trans fa.mem),shape,lt,eq,r,?_,?_,?_⟩
  · rw [ft.reg _ (by decide)]; simp [a,get_put,ptr]
  · rw [ft.reg _ (by decide)]; simp [a,get_put,cur.ptr]
  rw [run]
  execute_pc L.inputField_20 .. L.inputField_36
  simp only [get_put,ite_true,reduceCtorEq,ite_false]
  rw [step]
  exact readField atField (passKeep pass all) (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Input
