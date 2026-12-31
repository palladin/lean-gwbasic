import GWBasic.Proofs.Text.Expression.Builtin.Str.Fill
import GWBasic.Proofs.Text.Expression.Binary.Indexed
import GWBasic.Proofs.Text.Expression.Reserve

namespace GWBasic.Proofs.Text.Expression.Builtin.Str

open Spec (Value)
open Spec.MBF
open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas compared)
open Interactive.Entry.Packed (signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At Kept ptr start position plus)
open High (HasByte)

variable {n k j : Nat} {z : Int16} {s t : CPU.State} {pc dst : Int64} {gas : Nat}
  {m u : MachineState} {d e : MachineData} {v : Value} {bs : List UInt8} {b : UInt8}

/-! One pass through copyDigitsText reads one formatted byte, stores it and tests the updated index. -/

abbrev regs : List XReg := [.X0,.X8,.X19]

structure Copy (s : CPU.State) (d : MachineData) (n : Nat) (b : UInt8) (bs : List UInt8) (j : Nat) : Prop where
  filled : Filled d n b bs j
  src : bytesAt s 65408 bs
  pos : s.get .X19 = .ofNat 64 (65408+j)
  dest : s.get .X16 = ptr n + 2
  idx : s.get .X8 = .ofNat 64 j
  len : s.get .X20 = .ofNat 64 bs.length

theorem store (h : At (n+1) textpc%L.copyDigitsText_4 s m)
    (fill : Filled m.data n b bs j) (lt : j < bs.length)
    (byte : CPU.byte (s.get .X0) = bs[j])
    (pos : s.get .X16 = ptr n + 2) (idx : s.get .X8 = .ofNat 64 j) (gas : Nat) :
    ∃ u, At (n+1) textpc%L.copyDigitsText_8 s u ∧ Filled u.data n b bs (j+1) ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let addr := ptr n + BitVec.ofNat 64 (j+2)
  have := fill.small
  have := fill.short
  have p : addr.toNat = Temps.start n + (j+2) := plus fill.small (by omega)
  have hi : addr.toNat < 139264 := by rw [p,Temps.start];omega
  have mapped := h.area.mapped addr (by rw [p,Temps.start];omega) hi
  have loc : s.get .X16 + s.get .X8 = addr := by
    unfold addr
    rw [pos,idx,BitVec.add_assoc,Nat.add_comm j,BitVec.ofNat_add];rfl
  have act := Temps.storeIndexed (pc := textpc%L.copyDigitsText_4) (h.rep.state.data.pc s.pc)
    .X0 .X16 .X8 loc byte mapped
  obtain ⟨after,k,eq⟩ := h.save (by omega : Temps.start n ≤ addr.toNat) hi act gas
  exact ⟨_,after,fill.put lt,k,eq⟩

theorem copy (h : At (n+1) textpc%L.copyDigitsText s m) (span : Copy s m.data n b bs j)
    (lt : j < bs.length) (gas : Nat) :
    ∃ t u, Frame s t regs ∧ At (n+1)
      (if j+1 < bs.length then textpc%L.copyDigitsText else textpc%L.copyDigitsText_24) t u ∧
      Copy t u.data n b bs (j+1) ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have := span.filled.short
  obtain ⟨a,ha,ka,xa⟩ := Binary.lowLoad (reg:=.X0) h span.pos (by omega) (span.src j lt) (gas+5)
  let q := s.put .X0 (CPU.widen bs[j])
  have fq : Frame s q regs := Frame.refl.put (by decide)
  have byte : CPU.byte (q.get .X0) = bs[j] := by
    rw [get_put,ite_eq_left rfl];exact (by decide +kernel : ∀ b : UInt8, CPU.byte (CPU.widen b) = b) _
  obtain ⟨d,hd,fill,kd,xd⟩ := store ha (span.filled.keep ka) lt byte
    ((fq.reg _ (by decide)).trans span.dest) (by simp [get_put,span.idx]) (gas+4)
  let w := q.put .X19 (q.get .X19 + 1)
  let r := w.put .X8 (w.get .X8 + 1)
  let t := compared r .X8 (r.get .X20 <<< 0)
  have fr : Frame s r regs := (fq.put (by decide)).put (by decide)
  have idx : r.get .X8 = .ofNat 64 (j+1) := by
    simp [q,w,r,get_put,span.idx];simp only [BitVec.ofNat_add]
  have pos : r.get .X19 = .ofNat 64 (65408+(j+1)) := by
    simp [q,w,r,get_put,span.pos,←Nat.add_assoc];simp only [BitVec.ofNat_add]
  have len := (fr.reg .X20 (by decide)).trans span.len
  have flag : t.ge = decide (bs.length ≤ j+1) := by
    rw [Entry.compared_ge,BitVec.shiftLeft_zero,len,idx]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,decide_eq_true_iff,BitVec.le_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  obtain ⟨e,he,ke,xe⟩ := hd.step (textstep%L.copyDigitsText_8 q) (gas+3)
  obtain ⟨f,hf,kf,xf⟩ := he.step (textstep%L.copyDigitsText_12 w) (gas+2)
  obtain ⟨l,hl,kl,xl⟩ := hf.step (textstep%L.copyDigitsText_16 r) (gas+1)
  obtain ⟨u,last,ku,xu⟩ := hl.step (textstep%L.copyDigitsText_20 t) gas
  rw [flag] at last
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_le] at last
  have upper := ke.trans (kf.trans (kl.trans ku))
  exact ⟨t,u,fr.cmp,last,⟨fill.keep upper,span.src.same fr.mem,pos,
    (fr.reg _ (by decide)).trans span.dest,idx,len⟩,((Kept.upper ka).trans kd).trans (.upper upper),
    xa.trans (xd.trans (xe.trans (xf.trans (xl.trans xu))))⟩

/-! The renderer supplies a nonempty digit sequence, so the first pass of the copy loop is unconditional. -/

theorem loop {s : CPU.State} {j : Nat} {m : MachineState} (h : At (n+1) textpc%L.copyDigitsText s m) (span : Copy s m.data n b bs j)
    (lt : j < bs.length) (gas : Nat) :
    ∃ t u, Frame s t regs ∧ At (n+1) textpc%L.functionDone t u ∧
      Filled u.data n b bs bs.length ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+6*(bs.length-j)+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let g := gas+6*(bs.length-(j+1))+1
  obtain ⟨r,a,fr,hr,next,ka,ea⟩ := copy h span lt g
  rw [show gas+6*(bs.length-j)+1 = g+6 by unfold g;omega,ea]
  by_cases more : j+1 < bs.length
  · rw [ite_eq_left more] at hr
    obtain ⟨t,u,ft,last,fill,ku,eu⟩ := loop hr next more gas
    exact ⟨t,u,fr.trans ft,last,fill,ka.trans ku,eu⟩
  · rw [ite_eq_right more] at hr
    rw [show g = gas+1 by unfold g;omega]
    obtain ⟨u,last,k,eq⟩ := hr.step (textstep%L.copyDigitsText_24 r) gas
    have fill := next.filled.keep k
    rw [show j+1 = bs.length by omega] at fill
    exact ⟨r,u,fr,last,fill,ka.trans (.upper k),eq⟩
termination_by bs.length-j

/-! The first character is chosen from the numeric sign and written separately from the digits. -/

theorem choose (h : At (n+1) textpc%L.stringDigits_28 s m) (neg : s.get .X23 = signWord v.negative)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X0] ∧ At (n+1) textpc%L.positiveText t u ∧
      CPU.byte (t.get .X0) = prefixByte v ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let q := s.put .X0 32
  have fq : Frame s q [.X0] := Frame.refl.put (by decide)
  obtain ⟨a,ha,ka,ea⟩ := h.step (textstep%L.stringDigits_28 s) (gas+2)
  obtain ⟨d,hd,kd,ed⟩ := ha.branch false .X23 "positiveText" textpc%L.positiveText (gas+1)
  rw [fq.reg .X23 (by decide),neg] at hd
  cases eq : v.negative with
  | false =>
    rw [eq,ite_eq_left (by decide)] at hd
    exact ⟨gas+1,q,d,by omega,fq,hd,(by rw [prefixByte,eq,get_put,ite_eq_left rfl];rfl),ka.trans kd,ea.trans ed⟩
  | true =>
    rw [eq,ite_eq_right (by decide)] at hd
    obtain ⟨u,last,k,eu⟩ := hd.step (textstep%L.stringDigits_36 q) gas
    exact ⟨gas,_,u,Nat.le_refl _,fq.put (by decide),last,(by rw [prefixByte,eq,get_put,ite_eq_left rfl];rfl),
      ka.trans (kd.trans k),ea.trans (ed.trans eu)⟩

theorem header (h : At (n+1) textpc%L.stringDigits_24 s m)
    (small : n < 256) (short : bs.length ≤ 21) (pos : s.get .X16 = ptr n)
    (len : CPU.byte (s.get .X0) = (bs.length+1).toUInt8)
    (neg : s.get .X23 = signWord v.negative) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X0] ∧ At (n+1) textpc%L.positiveText_4 t u ∧
      Filled u.data n (prefixByte v) bs 0 ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,ha,byte,ka,_,ea⟩ := h.field small (by decide : 0 < 256) pos .X0 len (gas+4)
  have size : HasByte a.data (ptr n) (bs.length+1).toUInt8 := by simpa using byte
  obtain ⟨l,t,r,le,fr,hr,sign,kr,er⟩ := choose ha neg (gas+1)
  obtain ⟨g,rfl⟩ := splitGas l 1
  obtain ⟨u,last,first,ku,keep,eu⟩ := hr.field small (by decide : 1 < 256)
    ((fr.reg _ (by decide)).trans pos) .X0 sign g
  have p := position small
  have q := plus small (by decide : 1 < 256)
  have diff : ptr n ≠ ptr n + BitVec.ofNat 64 1 := fun e => by
    have := congrArg BitVec.toNat e;omega
  unfold Temps.start at p
  refine ⟨g,t,u,by omega,fr,last,⟨small,short,?_,first,fun i _ e => nomatch e⟩,
    (ka.trans (.upper kr)).trans ku,ea.trans (er.trans eu)⟩
  exact (keep _ diff).trans ((kr.memory _ _ (by omega) (by omega)).trans size)

/-! Allocate a string slot, save the size and sign, then start the byte loop with the two addresses. -/

abbrev writes : List XReg := [.X0,.X8,.X15,.X16,.X17,.X19,.X20,.X30]

theorem startCopy (h : At n textpc%L.stringDigits_8 s m)
    (small : n < 256) (short : bs.length ≤ 21) (source : bytesAt s 65408 bs)
    (len : s.get .X6 = .ofNat 64 bs.length) (neg : s.get .X23 = signWord v.negative) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t writes ∧ At (n+1) textpc%L.copyDigitsText t u ∧
      Copy t u.data n (prefixByte v) bs 0 ∧ t.get .X17 = .ofNat 64 n ∧ t.get .X15 = 1 ∧
      Kept n m.data u.data ∧
      Console.cycle .terminal (gas+21) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let a := s.put .X20 (s.get .X6)
  let r := a.put .X19 65408
  have fr : Frame s r [.X20,.X19] := (Frame.refl.put (by decide)).put (by decide)
  obtain ⟨m₁,h₁,k₁,e₁⟩ := h.step (textstep%L.stringDigits_8 s) (gas+20)
  obtain ⟨m₂,h₂,k₂,e₂⟩ := h₁.step (textstep%L.stringDigits_12 a) (gas+19)
  obtain ⟨q,m₃,fq,h₃,idx,pos,tag,_,k₃,e₃⟩ := Temps.call h₂ small
    (dst:=textpc%L.stringDigits_20) (textstep%L.stringDigits_16 r) (gas+8)
  have size : q.get .X20 = .ofNat 64 bs.length := by
    rw [fq.reg _ (by decide)];simp [a,get_put,len]
  let w := q.put .X0 (q.get .X20 + 1)
  have fw : Frame q w [.X0] := Frame.refl.put (by decide)
  have byte : CPU.byte (w.get .X0) = (bs.length+1).toUInt8 := by
    rw [get_put,ite_eq_left rfl,size,Entry.Packed.byte_nat]
    change (BitVec.ofNat 64 bs.length + BitVec.ofNat 64 1).toNat.toUInt8 = _
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sign : w.get .X23 = signWord v.negative := by
    rw [fw.reg _ (by decide),fq.reg _ (by decide),fr.reg _ (by decide),neg]
  obtain ⟨m₄,h₄,k₄,e₄⟩ := h₃.step (textstep%L.stringDigits_20 q) (gas+7)
  obtain ⟨l,y,m₅,le,fy,h₅,init,k₅,e₅⟩ := header h₄ small short
    ((fw.reg _ (by decide)).trans pos) byte sign (gas+2)
  obtain ⟨g,rfl⟩ := splitGas l 2
  obtain ⟨m₆,h₆,k₆,e₆⟩ := h₅.step (textstep%L.positiveText_4 y) (g+1)
  let z := y.put .X16 (y.get .X16 + 2)
  obtain ⟨u,last,k,eq⟩ := h₆.step (textstep%L.positiveText_8 z) g
  let t := z.put .X8 0
  have ft : Frame q t [.X0,.X16,.X8] :=
    (((fw.trans fy).weaken (by decide)).put (by decide)).put (by decide)
  have all : Frame s t writes := (fr.weaken (by decide)).trans
    ((fq.weaken (by decide)).trans (ft.weaken (by decide)))
  refine ⟨g,t,u,by omega,all,last,⟨init.keep (k₆.trans k),source.same all.mem,?_,?_,?_,
    (ft.reg _ (by decide)).trans size⟩,(ft.reg _ (by decide)).trans idx,(ft.reg _ (by decide)).trans tag,
    (Kept.upper (k₁.trans k₂)).trans (k₃.trans ((Kept.upper k₄).trans (k₅.trans (.upper (k₆.trans k))))),
    e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans (e₆.trans eq)))))⟩
  · rw [ft.reg _ (by decide),fq.reg _ (by decide)];simp [get_put]
  · simp [t,z,get_put,fy.reg .X16 (by decide),pos]
  · simp [t,get_put]

end GWBasic.Proofs.Text.Expression.Builtin.Str
