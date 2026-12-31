import GWBasic.Proofs.Text.Print.Using.Point

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put splitGas Scratch)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places : Nat} {pc dst : Int64}
  {b : UInt8} {cs : List Char} {c : Char} {neg : Bool} {d : MachineData} {p : Word} {z : Nat}
  {a : CPU.State}

/-! One loop iteration emits a digit and possibly a point. It either returns to the loop or proceeds to the sign. -/

theorem finishDigit (h : At n textpc%L.fieldPut_16 s m)
    (state : State s ((z%10).digitChar::cs) neg places (i+1)) (value : Carry s (z/10))
    (count : i+1 ≤ 128) (short : places ≤ 24) (room : (part z i places ++ cs).length ≤ 128) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ At n (nextPC (z/10) (i+1) places) t u ∧
      State t (part z i places ++ cs) neg places (i+1) ∧ Carry t (z/10) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+9) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,fr,path⟩ := decideDigit state value count short
  obtain ⟨j,b,lo,hb,kb,eb⟩ := h.walk path (gas+4)
  have last := state.keep fr
  have carry : Carry a (z/10) := value.keep (fun r _ => fr.reg r (by simp))
  by_cases same : i+1 = places
  · rw [ite_eq_left same] at hb
    rw [part,ite_eq_left same] at room ⊢
    obtain ⟨g,rfl⟩ := splitGas j 4
    obtain ⟨t,u,ft,hu,buf,left,ku,eu⟩ := putPoint hb last carry
      (by simp only [List.length_append,List.length_cons,List.length_nil] at room ⊢;omega) g
    rw [nextPC,ite_eq_left (.inl (by omega))]
    exact ⟨g,t,u,by omega,(Scratch.frame fr).trans ft,hu,buf,left,kb.trans ku,eb.trans eu⟩
  rw [ite_eq_right same] at hb
  rw [part,ite_eq_right same]
  exact ⟨j,a,b,by omega,Scratch.frame fr,hb,last,carry,kb,eb⟩

theorem iteration (h : At n textpc%L.fixedFieldDigit s m)
    (state : State s cs neg places i) (value : Carry s z)
    (count : i < 128) (short : places ≤ 24) (room : (part z i places ++ cs).length ≤ 128) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ At n (nextPC (z/10) (i+1) places) t u ∧
      State t (part z i places ++ cs) neg places (i+1) ∧ Carry t (z/10) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+17) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have fit : cs.length < 128 := by
    rw [List.length_append,part] at room
    split at room <;> simp at room <;> omega
  obtain ⟨j,b,d,low,fr,hd,buf,carry,kd,ed⟩ := putDigit h state value fit (gas+9)
  obtain ⟨l,rfl⟩ := splitGas j 9
  obtain ⟨g,t,u,lo,ft,last,buf',left,ku,eu⟩ := finishDigit hd buf carry count short room l
  exact ⟨g,t,u,by omega,fr.trans ft,last,buf',left,kd.trans ku,ed.trans eu⟩

theorem loop (h : At n (nextPC z i places) s m) (state : State s cs neg places i) (value : Carry s z)
    (count : i ≤ cs.length) (short : places ≤ 24) (room : (remaining z i places ++ cs).length ≤ 128)
    (k : Nat) (fit : (remaining z i places).length ≤ k) (gas : Nat) :
    ∃ g t u j, gas ≤ g ∧ Safe s t ∧ At n textpc%L.fieldMore_8 t u ∧
      State t (remaining z i places ++ cs) neg places j ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+17*k) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction k generalizing s m cs z i gas with
  | zero =>
    have off : ¬live z i places := fun active => (Nat.not_lt_of_ge fit) (nonempty active)
    rw [done off]
    unfold live at off
    rw [nextPC,ite_eq_right off] at h
    exact ⟨_,s,m,i,by omega,Scratch.refl,h,state,.refl _,rfl⟩
  | succ k ih =>
    by_cases active : live z i places
    case neg =>
      rw [done active]
      unfold live at active
      rw [nextPC,ite_eq_right active] at h
      exact ⟨_,s,m,i,by omega,Scratch.refl,h,state,.refl _,rfl⟩
    have := nonempty active
    rw [nextDigit active,List.append_assoc] at room ⊢
    rw [nextDigit active,List.length_append] at fit
    rw [List.length_append] at room
    have pos : 0 < (part z i places).length := by unfold part;split <;> simp
    have bigger : i+1 ≤ (part z i places ++ cs).length := by rw [List.length_append];omega
    unfold live at active
    rw [nextPC,ite_eq_left active] at h
    obtain ⟨l,a,b,le,fa,hb,next,left,kb,eb⟩ := iteration h state value (by omega) short (by omega) (gas+17*k)
    obtain ⟨p,rfl⟩ := splitGas l (17*k)
    obtain ⟨g,t,u,j,lo,ft,hu,final,ku,eu⟩ := ih hb next left bigger
      (by rw [List.length_append];omega) (by omega) p
    exact ⟨g,t,u,j,by omega,fa.trans ft,hu,final,kb.trans ku,by rw [Nat.mul_succ,←Nat.add_assoc,eb,eu]⟩

/-! Initialize the field buffer at 64640, suppress a negative sign on rounded zero, then run the digit loop. -/

structure Render (s : CPU.State) (z places : Nat) (neg : Bool) : Prop extends Carry s z where
  sign : s.get .X23 = Entry.Packed.signWord neg
  decimal : s.get .X7 = .ofNat 64 places
  ten : s.get .X5 = 10

abbrev startRegs : List XReg := [.X8,.X19,.X3,.X23]

theorem beginBody (h : Render s z places neg) (base : s.get .X25 = 0#64) :
    ∃ t, Frame s t startRegs ∧ Path 6 textpc%L.renderField s textpc%L.fixedFieldDigit t ∧
      State t [] (neg && z != 0) places 0 ∧ Carry t z := by
  let a := (s.put .X8 64640).put .X8 64640
  let b := (a.put .X19 64640).put .X3 0
  have f : Frame s b startRegs := by unfold b a;keep_registers
  have path : Path 5 textpc%L.renderField s
      (if s.get .X17 != 0 then textpc%L.fixedFieldDigit else textpc%L.renderField_20) b := by
    have run := steps% L.renderField .. L.renderField_16 from s
    simpa [get_put,base,b,a] using run
  have ptr : b.get .X19 = .ofNat 64 (offset []) := by simp [b,a,get_put,offset]
  have endAt : b.get .X8 = 64640 := by simp [b,a,get_put]
  have count : b.get .X3 = 0 := by simp [b,get_put]
  by_cases zero : z = 0
  · rw [ite_eq_right (mt bne_iff_ne.mp (fun ne => ne (h.zero.mpr zero)))] at path
    let t := b.put .X23 0
    have fr : Frame s t startRegs := f.put (by decide)
    refine ⟨t,fr,path.add (.step (textstep%L.renderField_20 b)),⟨⟨bytesAt.nil,by simp⟩,?_,?_,?_,
      (fr.reg _ (by decide)).trans h.decimal,(fr.reg _ (by decide)).trans h.ten,?_⟩,h.toCarry.keep ?_⟩
    · simp [t,get_put,ptr]
    · simp [t,get_put,endAt]
    · simp [t,get_put,zero,Entry.Packed.signWord]
    · simp [t,get_put,count]
    · intro r hr;simp at hr;rcases hr with rfl|rfl <;> exact fr.reg _ (by decide)
  rw [ite_eq_left (bne_iff_ne.mpr (mt h.zero.mp zero))] at path
  refine ⟨b,f,path.extend (by decide),⟨⟨bytesAt.nil,by simp⟩,ptr,endAt,?_,
    (f.reg _ (by decide)).trans h.decimal,(f.reg _ (by decide)).trans h.ten,count⟩,h.toCarry.keep ?_⟩
  · simp [b,a,get_put,h.sign,bne_iff_ne.mpr zero]
  · intro r hr;simp at hr;rcases hr with rfl|rfl <;> exact f.reg _ (by decide)

theorem renderBody (h : At n textpc%L.renderField s m) (data : Render s z places neg)
    (small : z < 10^90) (short : places ≤ 24) (gas : Nat) :
    ∃ g t u i, gas ≤ g ∧ Safe s t ∧ At n textpc%L.fieldMore_8 t u ∧
      State t (body z places) (neg && z != 0) places i ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1553) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,fr,path,state,carry⟩ := beginBody data h.rep.safe.base
  obtain ⟨j,b,le,hb,kb,eb⟩ := h.walk path (gas+1547)
  have entry : nextPC z 0 places = textpc%L.fixedFieldDigit := by simp [nextPC]
  rw [←entry] at hb
  obtain ⟨l,rfl⟩ := splitGas j (17*91)
  have fit : (remaining z 0 places).length ≤ 91 := by rw [start];exact bound small short
  obtain ⟨g,t,u,i,lo,ft,last,buf,ku,eu⟩ := loop hb state carry (by simp) short
    (by rw [List.append_nil];omega) 91 fit l
  rw [List.append_nil,start] at buf
  exact ⟨g,t,u,i,by omega,(Scratch.frame fr).trans ft,last,buf,kb.trans ku,eb.trans eu⟩

/-! The minus, overflow marker and padding all prepend a single literal byte to the buffer. -/

structure TextAt (s : CPU.State) (cs : List Char) : Prop extends Suffix s cs where
  ptr : s.get .X19 = .ofNat 64 (offset cs)

def prior (s : CPU.State) (c : Char) :=
  (s.put .X0 (CPU.widen c.toNat.toUInt8)).put .X19 (s.get .X19 - 1)

theorem prepend (h : At n pc s m) (buf : TextAt s cs)
    (room : cs.length < 128) (small : c.toNat ≤ 255)
    (path : Path 2 pc s dst (prior s c)) (gas : Nat)
    (ins : ImageIndex.opcode dst = ⟨.W32,.STRB XReg.X0 (Expression.Temps.field 0 .X19)⟩ := by rfl)
    (bound : index dst < ImageIndex.codeSize := by decide +kernel)
    (valid : addressOK ImageIndex.codeSize (dst+4) := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ (∀ r ∉ [XReg.X0,.X19], t.get r = s.get r) ∧ TextAt t (c::cs) ∧
      At n (dst+4) t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨j,b,lo,hb,kb,eb⟩ := h.walk path (gas+1)
  have f : Frame s (prior s c) [.X0,.X19] := (Frame.refl.put (by decide)).put (by decide)
  have ptr : (prior s c).get .X19 = .ofNat 64 (offset (c::cs)) := by
    simp [prior,get_put,buf.ptr]; exact dec room
  have val : CPU.byte ((prior s c).get .X0) = c.toNat.toUInt8 := by simp [prior,get_put,Entry.byte_widen]
  obtain ⟨g,rfl⟩ := splitGas j 1
  obtain ⟨t,u,ft,eq,last,hu,ku,eu⟩ := stored hb (buf.toSuffix.same f.mem) room ptr small val g ins bound valid
  exact ⟨g,t,u,by omega,(Scratch.frame f).trans ft,fun r hr => (eq r).trans (f.reg _ hr),
    ⟨last,(eq _).trans ptr⟩,hu,kb.trans ku,eb.trans eu⟩

theorem minus (h : At n textpc%L.fieldMore_8 s m)
    (state : State s cs neg places i) (room : cs.length < 128) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ TextAt t (if neg then '-'::cs else cs) ∧
      t.get .X8 = 64640 ∧ At n textpc%L.fieldLength t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := h.step (textstep%L.fieldMore_8 _) (gas+3)
  have buf : TextAt s cs := ⟨state.toSuffix,state.ptr⟩
  cases neg with
  | false =>
    rw [state.sign,ite_eq_left (by decide)] at hb
    exact ⟨gas+3,s,b,by omega,Scratch.refl,buf,state.base,hb,kb,eb⟩
  | true =>
    rw [state.sign,ite_eq_right (by decide)] at hb
    have path : Path 2 textpc%L.fieldMore_12 s textpc%L.fieldMore_20 (prior s '-') := by
      have p := steps% L.fieldMore_12 .. L.fieldMore_16 from s
      simp only [get_put,reduceCtorEq,ite_false] at p
      exact p
    obtain ⟨g,t,u,le,ft,eq,last,hu,ku,eu⟩ := prepend hb buf room (by decide) path gas
    exact ⟨g,t,u,le,ft,last,(eq _ (by decide)).trans state.base,hu,kb.trans ku,eb.trans eu⟩

end GWBasic.Proofs.Text.Print.Using
