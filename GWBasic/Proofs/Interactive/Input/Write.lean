import GWBasic.Proofs.Interactive.Input.Validate
import GWBasic.Proofs.Interactive.Input.Receive

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value Variable NumericType)
open Packed
open Assignment (name)

variable {s : Spec.State} {m : CPU.State} {gas stop budget : Nat} {xs ys : Code} {v : Value}
  {i : Fin 26} {kind : NumericType} {endAt : Nat} {req : Spec.Request}

verify_pc L.inputValue_12 .. L.inputValue_28
verify_pc L.inputValue_112 .. L.inputValue_132

set_option maxHeartbeats 1500000 in
private theorem warningBytes : Message pc%L.inputValue_32 pc%L.inputValue_112
    "Overflow\r\n".toUTF8.data.toList := by emit_bytes

private def inputSite : Conversion.Site pc%L.inputValue_16 pc%L.writeField :=
  ⟨pc%L.inputValue_20,pc%L.inputValue_24,pc%L.inputValue_32,pc%L.inputValue_112,6,by decide,
    ⟨fun _ _ => more (step%L.inputValue_16 _),fun _ _ => more (step%L.inputValue_20 _)⟩,
    by test_carry step%L.inputValue_24 step%L.inputValue_28,warningBytes,
    by set_max L.inputValue_112 .. L.inputValue_132⟩

verify_pc L.writeField .. L.writeField_4

variable {pairs : List (Variable × Value)} {input : Value}

abbrev atNames (req : Spec.Request) (xs : Code) := {req.resume with body := xs}

def Continue (req : Spec.Request) (stop endAt budget : Nat) (xs ys : Code)
    (pairs : List (Variable × Value)) : Prop :=
  ∀ {s m gas}, Status s (atNames req xs) stop m → Buffer stop xs m →
    m.get .X3 = .ofNat 64 (address stop xs) → At endAt ys m → m.get .X6 = 63996 →
    budget ≤ gas → Sim (Spec.receive.commit .terminal req s pairs) (exec gas pc%L.fieldEnd m)

private theorem store (ctx : Status s (atNames req xs) stop m) (buf : Buffer stop xs m)
    (ptr : m.get .X3 = .ofNat 64 (address stop xs)) (data : At endAt ys m)
    (mode : m.get .X6 = 63996) (dest : m.get .X2 = .ofNat 64 (slot i kind)) (val : Holds m v)
    (conv : outcome (input.coerceTo kind) = some v) (next : Continue req stop endAt budget xs ys pairs)
    (lo : budget+82 ≤ gas) :
    Sim (Spec.receive.commit .terminal req (Spec.store s (name i kind) v) pairs)
      (exec gas pc%L.writeField m) := by
  obtain ⟨j,rfl⟩ : ∃ j, gas = j+80+2 := ⟨gas-82,by omega⟩
  let a := (m.put .X19 (m.get .X2)).put .X30 pc%L.fieldEnd
  have link : Frame m a [.X19,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have pos : a.get .X19 = .ofNat 64 (slot i kind) := by simp [a,get_put,dest]
  have fit : slot i kind + bytes v.kind ≤ 1024 := by
    rw [coerced_kind conv]; exact Assignment.slotBound _ _
  obtain ⟨g,t,left,wr,_,run⟩ := writeValue (val.frame link) pos (by omega) j
  have write : Assignment.Write m t i kind v :=
    (wr.weaken (by decide)).before (link.weaken (by decide))
  obtain ⟨status, cur⟩ := Assignment.preserve ctx data conv write
  have program : Buffer stop xs t := by
    apply buf.preserve
    intro j bs bytes low high
    apply write.preserve (by rw [Packed.size,storageValue_kind]; omega) bytes (by omega)
    rw [Packed.size,storageValue_kind]; omega
  rw [show CPU.returnPC a .X30 = pc%L.fieldEnd by simp [a,CPU.returnPC,get_put]; rfl] at run
  execute_pc L.writeField .. L.writeField_4
  rw [run]
  exact next status program ((write.reg _ (by decide)).trans ptr) cur
    ((write.reg _ (by decide)).trans mode) (by omega)

theorem write (ctx : Status s (atNames req xs) stop m) (buf : Buffer stop xs m)
    (ptr : m.get .X3 = .ofNat 64 (address stop xs)) (data : At endAt ys m)
    (mode : m.get .X6 = 63996) (dest : m.get .X2 = .ofNat 64 (slot i kind)) (val : Holds m input)
    (next : Continue req stop endAt budget xs ys pairs) (base : 1160000 ≤ budget)
    (lo : budget+497 ≤ gas) :
    Sim (Spec.receive.commit .terminal req s ((name i kind,input)::pairs))
      (exec gas pc%L.inputValue m) := by
  obtain ⟨j,rfl⟩ := splitGas gas 3
  execute_pc L.inputValue .. L.inputValue_8
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,mode]
  rw [ite_eq_right (by decide)]
  let b := compared (m.put .X0 63995) .X6 63995
  have fb : Frame m b [.X0] := (Frame.refl.put (by decide)).cmp
  obtain ⟨k,rfl⟩ : ∃ k, j = k+8+1 := ⟨j-9,by omega⟩
  obtain ⟨g,c,left,step,fc,width⟩ := Assignment.counterWidth ((fb.reg _ (by decide)).trans dest) pc%L.inputValue_16 k
  change exec _ _ (b.put .X30 pc%L.inputValue_16) = _ at step
  rw [more (step%L.inputValue_12 _),step]
  have f : Frame m c [.X0,.X8,.X30] := (fb.weaken (by decide)).trans (fc.weaken (by decide))
  obtain ⟨l,rfl⟩ := splitGas g 403
  obtain ⟨z,t,low,result⟩ := inputSite.run (val.frame f) width l
  have h := ctx.keep f
  have cur := data.keep f
  rw [Spec.receive.commit,Spec.evaluate,show (name i kind).kind = kind from rfl]
  generalize eq : input.coerceTo kind = r at result ⊢
  cases result with
  | ok ft out run =>
    rw [run]
    exact store (input := input) (h.keep ft) (buf.keep (ft.mem.trans f.mem))
      (by rw [ft.reg _ (by decide),f.reg _ (by decide),ptr]) (cur.keep ft)
      (by rw [ft.reg _ (by decide),f.reg _ (by decide),mode])
      (by rw [ft.reg _ (by decide),f.reg _ (by decide),dest]) out
      (by rw [eq]; rfl) next (by omega)
  | error ft run =>
    rw [run]
    exact Expression.diagnostic (p := atNames req xs) .overflow (h.keep ft) (by unfold Expression.reserve; split <;> omega)
  | warning ft col out run =>
    rw [run]
    apply Match.output
    exact store (input := input) (h.col ft (col := 0) (by decide) col) (buf.keep (ft.mem.trans f.mem))
      (by rw [ft.reg _ (by decide),f.reg _ (by decide),ptr]) (cur.keep ft)
      (by rw [ft.reg _ (by decide),f.reg _ (by decide),mode])
      (by rw [ft.reg _ (by decide),f.reg _ (by decide),dest]) out
      (by rw [eq]; rfl) next (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Input
