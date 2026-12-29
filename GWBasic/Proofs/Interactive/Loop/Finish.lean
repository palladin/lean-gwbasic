import GWBasic.Proofs.Interactive.Loop.Convert

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value NumericType Counter)
open Packed Arithmetic
open Stack (base Parameters)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop budget : Nat} {xs : Code}
  {v : Value} {c : Counter} {j : Fin 26} {kind : NumericType} {fs : List Spec.Frame}

/-- Write the converted sum to the scalar bank, recover the top frame,
and test the new counter value against the bound. -/
theorem finish (h : Status s p stop m) (cur : Cursor stop xs m)
    (stack : s.stack = .loop c :: fs) (params : Parameters c m (base fs.length) j kind)
    (dest : m.get .X2 = .ofNat 64 (slot j kind)) (val : Holds m v)
    (typed : v.kind = kind) (lo : budget+261 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.incremented_24 m = exec g
      (resultPC false (Spec.pastLimit v c.bound c.stride)) t ∧
      Status (update s c v) p stop t ∧ Cursor stop xs t ∧
      t.get .X8 = .ofNat 64 (base fs.length) := by
  obtain ⟨l,rfl⟩ := splitGas gas 2
  obtain ⟨k,rfl⟩ := splitGas l 80
  let a := m.put .X19 (m.get .X2)
  have fa : Frame m a [.X19] := Frame.refl.put (by decide)
  have room := topRoom h.active stack
  obtain ⟨g,b,left,first,hb,cb,pb,x2,_,code⟩ :=
    storeCounter (h.keep fa) (cur.keep fa) (keepParams params fa) room
      (by simp [a,get_put,dest]) (val.frame fa) typed pc%L.incremented_32 k
  obtain ⟨i,rfl⟩ := splitGas g 1
  obtain ⟨d,rfl⟩ := splitGas i 5
  obtain ⟨u,second,fu,ptr⟩ := topCall hb.active stack pc%L.incremented_36 d
  let z := u.put .X6 63998
  have f : Frame b z (.X6 :: .X30 :: Stack.accessRegs) := (fu.weaken (by decide)).put (by decide)
  obtain ⟨q,rfl⟩ := splitGas d 1
  obtain ⟨r,t,low,third,ft⟩ := test (s := update s c v) (initial := false)
    (hb.keep f).active.stored (keepParams pb f)
    ((f.reg _ (by decide)).trans (x2.trans ((fa.reg _ (by decide)).trans dest)))
    ((f.reg _ (by decide)).trans code) (by simp [z,get_put,ptr]) (by omega)
    (by simp [Phase,z,get_put]) (by omega : budget+172 ≤ q)
  rw [readUpdate] at third
  refine ⟨r,t,low,?_,(hb.keep f).keep ft,(cb.keep f).keep ft,
    (ft.reg _ (by decide)).trans (by simp [z,get_put,ptr])⟩
  execute_pc L.incremented_24 .. L.incremented_28
  change exec _ _ (a.put .X30 pc%L.incremented_32) = _ at first
  change exec _ _ (b.put .X30 pc%L.incremented_36) = _ at second
  rw [first,more (step%L.incremented_32 _),second,more (step%L.incremented_36 _)]
  exact third

abbrev Success (p : Spec.Cursor) (xs : Code) (c : Counter) (fs : List Spec.Frame)
    (budget : Nat) (next : Spec.State → Value → Spec.Response) : Prop :=
  ∀ {s stop m gas v}, Status (update s c v) p stop m → Cursor stop xs m →
    s.stack = .loop c :: fs → m.get .X8 = .ofNat 64 (base fs.length) →
    budget ≤ gas → Sim (next s v)
      (exec gas (resultPC false (Spec.pastLimit v c.bound c.stride)) m)

private theorem checked {next : Spec.State → Value → Spec.Response}
    (h : Status s p stop m) (cur : Cursor stop xs m)
    (stack : s.stack = .loop c :: fs) (params : Parameters c m (base fs.length) j kind)
    (mode : m.get .X6 = 63999) (dest : m.get .X2 = .ofNat 64 (slot j kind))
    (val : Holds m v)
    (plain : v.coerceTo kind = .error .overflow ∨ ∃ z, v.coerceTo kind = .ok z)
    (ok : Success p xs c fs budget next) (reserve : Expression.reserve p ≤ budget)
    (lo : budget+644 ≤ gas) :
    Sim (Spec.evaluate .terminal s p.line (v.coerceTo c.name.kind) next)
      (exec gas pc%L.atomReady m) := by
  obtain ⟨g,t,left,run,ft,res⟩ := convert mode dest val (by omega : budget+261+383 ≤ gas)
  rw [run,show c.name.kind = kind by rw [params.name]]
  rcases plain with bad | ⟨w,good⟩
  · rw [bad]
    exact Expression.diagnostic .overflow (h.keep ft) (by omega)
  rw [good] at res ⊢
  rcases res with bad | actual
  · contradiction
  cases actual with
  | ordinary held _ =>
    have typed := coerced_kind (show outcome (v.coerceTo kind) = some w by rw [good]; rfl)
    obtain ⟨r,u,low,step,hu,cu,ptr⟩ := finish (h.keep ft) (cur.keep ft) stack
      (keepParams params ft) ((ft.reg _ (by decide)).trans dest) held typed left
    simp only [Conversion.exitPC,step]
    exact ok hu cu stack ptr low

def add (s : Spec.State) (c : Counter) :=
  (Spec.applyOp .plus (counterValue s c) c.stride).bind (Value.coerceTo c.name.kind)

theorem runIncrement {next : Spec.State → Value → Spec.Response}
    (h : Status s p stop m) (cur : Cursor stop xs m)
    (stack : s.stack = .loop c :: fs) (params : Parameters c m (base fs.length) j kind)
    (dest : m.get .X2 = .ofNat 64 (slot j kind))
    (ptr : m.get .X8 = .ofNat 64 (base fs.length))
    (ok : Success p xs c fs budget next) (reserve : Expression.reserve p ≤ budget)
    (lo : budget+2550 ≤ gas) :
    Sim (Spec.evaluate .terminal s p.line (add s c) next) (exec gas pc%L.increment m) := by
  have room := topRoom h.active stack
  obtain ⟨g,t,left,ft,mode,done⟩ := increment (s := s) h.active.stored params dest ptr
    (by omega) (by omega : budget+644+1906 ≤ gas)
  have plain := ordinary (variableKind h.active.stored params) params.stepKind params.narrow
  have held := keepParams params ft
  have pos := (ft.reg _ (by decide)).trans dest
  rw [add,Spec.applyOp,Value.combine]
  generalize Value.binary .plus (counterValue s c) c.stride = result at done plain ⊢
  cases done with
  | ok low fu val step =>
    rw [step]
    exact checked ((h.keep ft).keep fu) ((cur.keep ft).keep fu) stack (keepParams held fu)
      ((fu.reg _ (by decide)).trans mode) ((fu.reg _ (by decide)).trans pos)
      val plain ok reserve (by omega)
  | warning low fu col val step =>
    rw [step]
    exact Match.output "Overflow\r\n".toUTF8.data.toList <|
      checked ((h.keep ft).col (col := 0) fu (by decide) col) ((cur.keep ft).keep fu) stack
        (keepParams held fu) ((fu.reg _ (by decide)).trans mode) ((fu.reg _ (by decide)).trans pos)
        val plain ok reserve (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
