import GWBasic.Proofs.Text.Expression.Bytes

namespace GWBasic.Proofs.Text.Expression.Temps

open Core AArch64 Interactive
open Interactive.Entry (located Frame get_put compared compared_eq)
open Kraken.AArch64 (MachineData MachineState XReg)
open High (HasByte)
open ImageIndex (opcode pollPC)

variable {s t : CPU.State} {m u : MachineState} {d e f : MachineData} {p q : Word} {n a gas : Nat}
  {b : UInt8} {pc dst : Int64}

/-! Idle produces an empty string. A byte, even zero, produces a
one-byte string. Either case allocates exactly one temporary slot. -/

def fieldValue (r : Option UInt8) : Word :=
  match r with
  | none => 256
  | some v => CPU.widen v

def len (r : Option UInt8) : UInt8 := if r.isSome then 1 else 0

def keyCost (r : Option UInt8) : Nat := if r.isSome then 18 else 14

structure Key (n : Nat) (r : Option UInt8) (s : CPU.State) (d : MachineData) : Prop where
  tag : s.get .X15 = 1
  idx : s.get .X17 = .ofNat 64 n
  length : HasByte d (ptr n) (len r)
  byte : ∀ b, r = some b → HasByte d (ptr n + 1) b

theorem singleAt (h : At (n+1) pc s m) (small : n < 256)
    (val : s.get .X16 = ptr n) (ch : s.get .X19 = CPU.widen b) (gas : Nat)
    (oneStep : Block.atInstruction pc s = .ok (.internal,located (pc+4) (s.put .X0 1)))
    (finish : Block.atInstruction (pc+4+4+4) (s.put .X0 1) = .ok (.internal,located dst (s.put .X0 1)))
    (lenOp : opcode (pc+4) = ⟨.W32,.STRB (XReg.X0) (field 0)⟩ := by rfl)
    (dataOp : opcode (pc+4+4) = ⟨.W32,.STRB (XReg.X19) (field 1)⟩ := by rfl)
    (plain : pc ≠ pollPC := by decide +kernel)
    (bound : index (pc+4) < ImageIndex.codeSize := by decide +kernel)
    (valid : addressOK ImageIndex.codeSize (pc+4+4) := by decide +kernel)
    (bound' : index (pc+4+4) < ImageIndex.codeSize := by decide +kernel)
    (valid' : addressOK ImageIndex.codeSize (pc+4+4+4) := by decide +kernel)
    (last : pc+4+4+4 ≠ pollPC := by decide +kernel) :
    ∃ t u, Frame s t [.X0] ∧ At (n+1) dst t u ∧
      HasByte u.data (ptr n) 1 ∧ HasByte u.data (ptr n + 1) b ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := s.put .X0 1
  have fr : Frame s t [.X0] := Frame.refl.put (by decide)
  have addr := (fr.reg .X16 (by decide)).trans val
  have one : CPU.byte (t.get .X0) = 1 := by rw [show t.get .X0 = 1 by simp [t,get_put]];rfl
  have value : CPU.byte (t.get .X19) = b := by
    rw [fr.reg _ (by decide),ch]
    exact (by decide +kernel : ∀ x : UInt8, CPU.byte (CPU.widen x) = x) _
  obtain ⟨u,h1,k1,x1⟩ := h.step oneStep (gas+3) plain
  obtain ⟨v,h2,length,k2,_,x2⟩ := h1.field small (j := 0) (by decide) addr .X0 one (gas+2) lenOp bound valid
  change At (n+1) (pc+4+4) t v at h2
  obtain ⟨y,h3,byte,k3,preserve,x3⟩ := h2.field small (j := 1) (by decide) addr .X19 value (gas+1) dataOp bound' valid'
  change At (n+1) (pc+4+4+4) t y at h3
  obtain ⟨z,h4,k4,x4⟩ := h3.step finish gas last
  have ne : ptr n ≠ ptr n + BitVec.ofNat 64 1 := by
    intro eq
    have := congrArg BitVec.toNat eq
    rw [position small,plus small (by decide)] at this;omega
  have pos := position small
  have pos' := plus (j := 1) small (by decide)
  unfold start at pos pos'
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at length
  refine ⟨t,z,fr,h4,?_,?_,(((Kept.upper k1).trans k2).trans k3).trans (.upper k4),
    x1.trans (x2.trans (x3.trans x4))⟩
  · exact (k4.memory _ _ (by omega) (by omega)).trans ((preserve _ ne).trans length)
  · change HasByte z.data (ptr n + BitVec.ofNat 64 1) b
    exact (k4.memory _ _ (by omega) (by omega)).trans byte

theorem single (h : At (n+1) textpc%L.keyFunction_44 s m) (small : n < 256)
    (val : s.get .X16 = ptr n) (ch : s.get .X19 = CPU.widen b) (gas : Nat) :
    ∃ t u, Frame s t [.X0] ∧ At (n+1) textpc%L.atomReady t u ∧
      HasByte u.data (ptr n) 1 ∧ HasByte u.data (ptr n + 1) b ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  exact singleAt h small val ch gas (textstep%L.keyFunction_44 s)
    (textstep%L.keyFunction_56 (s.put .X0 1))

abbrev keyRegs : List XReg := [.X0,.X30,.X17,.X16,.X15,.X19]

theorem make (r : Option UInt8) (h : At n textpc%L.keyFunction_28 s m) (small : n < 256)
    (val : s.get .X0 = fieldValue r) (gas : Nat) :
    ∃ t u, Frame s t keyRegs ∧ At (n+1) textpc%L.atomReady t u ∧ Key n r t u.data ∧
      Kept n m.data u.data ∧ Console.cycle .terminal (gas+keyCost r) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  let a := s.put .X19 (s.get .X0)
  let c := a.put .X30 textpc%L.keyFunction_36
  have fr : Frame s c keyRegs := (Frame.refl.put (by decide)).put (by decide)
  have lr : CPU.returnPC c .X30 = textpc%L.keyFunction_36 := by
    unfold CPU.returnPC c
    rw [get_put,ite_eq_left rfl];rfl
  let extra := if r.isSome then 4 else 0
  obtain ⟨u,h1,k1,x1⟩ := h.step (textstep%L.keyFunction_28 s) (gas+extra+13)
  obtain ⟨v,h2,k2,x2⟩ := h1.step (textstep%L.keyFunction_32 a) (gas+extra+12)
  obtain ⟨t,b,changed,ready,idx,ptr',tag,len',k3,x3⟩ := allocate (s := c) h2 small (gas+extra+2)
  rw [lr] at ready
  have ch : t.get .X19 = fieldValue r := by
    rw [changed.reg _ (by decide)]
    simp [c,a,get_put,val]
  let q := compared t .X19 256
  have both : Frame s q keyRegs := (fr.trans (changed.weaken (by decide))).cmp
  obtain ⟨y,h4,k4,x4⟩ := ready.step (textstep%L.keyFunction_36 t) (gas+extra+1)
  obtain ⟨z,h5,k5,x5⟩ := h4.step (textstep%L.keyFunction_40 q) (gas+extra)
  have same := x1.trans (x2.trans (x3.trans (x4.trans x5)))
  have kept : Kept n m.data z.data := ((Kept.upper (k1.trans k2)).trans k3).trans (.upper (k4.trans k5))
  have cmp : q.equal = true ↔ fieldValue r = 256 := by
    unfold q;rw [compared_eq,ch,beq_iff_eq]
  cases r with
  | none =>
    rw [ite_eq_left (cmp.mpr rfl)] at h5
    have p := position small
    unfold start at p
    exact ⟨q,z,both,h5,⟨tag,idx,((k4.trans k5).memory _ _ (by omega) (by omega)).trans len',
      fun _ bad => by cases bad⟩,kept,same⟩
  | some v =>
    have diff : ∀ b : UInt8, fieldValue (some b) ≠ 256 := by decide +kernel
    rw [ite_eq_right (mt cmp.mp (diff v))] at h5
    obtain ⟨f,w,last,h6,len,byte,k6,x6⟩ := single h5 small ptr' ch gas
    exact ⟨f,w,both.trans (last.weaken (by decide)),h6,
      ⟨(last.reg _ (by decide)).trans tag,(last.reg _ (by decide)).trans idx,
        len,fun _ e => by cases e;exact byte⟩,kept.trans k6,same.trans x6⟩

/-! Synchronize the entire INKEY$ request. Closure restores SP and
exits. All other replies return through atomReady, including NUL. -/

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
