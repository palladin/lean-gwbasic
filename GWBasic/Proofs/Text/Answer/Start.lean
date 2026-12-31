import GWBasic.Proofs.Text.Answer.Reentry
import GWBasic.Proofs.Text.Accept

namespace GWBasic.Proofs.Text.Answer

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put get_write)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize code)
open Statement (Fragment)
open Expression.Symbols

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {pc dst : Int64} {loc : Option Nat} {lines : List Spec.Line}
  {gas n i j a last : Nat} {b : UInt8} {p : Word} {r : Fragment} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg} {line : List UInt8} {flag : UInt8} {v : CPU.State}
  {y : MachineState}

/-! The pending-answer flag remains set across the BL and RET of device_accept. The editor runs in a separate buffer until submission. -/

section
open GWBasic.Proofs.Text.Reader

verify_text L.lineWait .. L.lineWait
verify_text L.lineWait_8 .. L.lineWait_8
verify_text L.waitForInput_16 .. L.waitForInput_16

structure Parked (s : CPU.State) (m : MachineState) (flag : UInt8) (u : MachineState) : Prop where
  high : CPU.PreservesUpper m.data u.data
  read : High.HasByte u.data 876 flag
  state : ∃ t, Block.Represents t u ∧ Frame (s.write 876 flag) t [.X30]

theorem Parked.nonzero (h : Parked s m flag u) (ne : flag ≠ 0) :
    Mem.loadBytes u.data.dmem 876 1 ≠ some [0] := by
  rw [h.read]
  simp [ne]

private theorem acceptCall (rep : Block.Represents (located pc (s.write 876 flag)) u)
    (high : CPU.PreservesUpper m.data u.data) (read : High.HasByte u.data 876 flag)
    (jump : Block.atInstruction pc (s.write 876 flag) =
      .ok (.internal,located textpc%L.accept (s.write 876 flag)))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ b, Parked s m flag b ∧
      Console.cycle .terminal (gas+3) (.running none u) = .pure (.next (accept [] b)) := by
  obtain ⟨a,step,first,ka⟩ := Block.single rep plain jump
  obtain ⟨b,call,next,kb⟩ := Block.single first
    (by change (textpc%L.accept : Int64) ≠ ImageIndex.pollPC;decide +kernel) (textstep%L.accept _)
  obtain ⟨c,ret,last,kc⟩ := Block.single next
    (by change (textpc%L.device_accept : Int64) ≠ ImageIndex.pollPC;decide +kernel)
    (textstep%L.device_accept _)
  have f : Frame (s.write 876 flag) ((s.write 876 flag).put .X30 textpc%L.accept_4) [.X30] :=
    Frame.refl.put (by decide)
  refine ⟨c,⟨high.trans (ka.trans (kb.trans kc)),?_,_,last,⟨f.mem,f.reg⟩⟩,?_⟩
  · have eq := last.state.data.mem 876 (by decide)
    have old := rep.state.data.mem 876 (by decide)
    exact eq.trans (old.symm.trans read)
  · rw [Statement.internal_cycle step (gas+2),Block.physical_eq,Block.physical,advance,call]
    dsimp only
    rw [advance,ret]
    rfl

theorem park (off : Int64) (rep : Block.Represents (located pc s) m)
    (addr : s.get reg + BitVec.ofInt 64 off.toInt = 876) (value : CPU.byte (s.get .X0) = flag)
    (jump : Block.atInstruction (pc+4) (s.write 876 flag) =
      .ok (.internal,located textpc%L.accept (s.write 876 flag)))
    (gas : Nat)
    (op : opcode pc = ⟨.W32,.STRB XReg.X0 (Expression.Temps.field off reg)⟩ := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel)
    (plain : pc+4 ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ u, Parked s m flag u ∧
      Console.cycle .terminal (gas+4) (.running none m) = .pure (.next (accept [] u)) := by
  have data : CPU.DataRep s m.data := rep.state.data.pc s.pc
  have run := Expression.Temps.storeByte (pc:=pc) (r:=.X0) (off:=off) (base:=reg) (p:=876)
    data addr value ⟨_,data.mem _ (by decide)⟩
  rw [←op] at run
  have eq := Zero.internal (gas+3) rep run bound (by rw [op];exact nofun)
  have next := Zero.represents (dst:=pc+4) rep (data.write 876 flag) rfl valid
  rw [eq]
  exact acceptCall next (Heap.upper (p:=876) (bs:=[flag]) _ (by change 876+1 ≤ 65536;decide))
    (High.getByte ..) jump gas plain

theorem lineWait (h : Active w env shadow loc lines textpc%L.lineWait s m) (gas : Nat) :
    ∃ y u, Frame s y [.X0] ∧ Active w env shadow loc lines textpc%L.lineWait_4 y u ∧
      CPU.PreservesUpper m.data u.data ∧ ∃ a, Parked y u 2 a ∧
      Console.cycle .terminal (gas+5) (.running none m) = .pure (.next (accept [] a)) := by
  have fr : Frame s (s.put .X0 2) [.X0] := Frame.refl.put (by decide)
  obtain ⟨u,hu,high,eq⟩ := h.advance fr (textstep%L.lineWait _) (gas+4)
  refine ⟨_,_,fr,hu,high,?_⟩
  rw [eq]
  exact park 876 (reg:=.X25) hu.here.rep (by
    rw [show (s.put .X0 2).get .X25 = 0 from hu.here.rep.safe.base];rfl)
    (by rw [get_put,ite_eq_left rfl];rfl) (textstep%L.lineWait_8 _) gas

end

/-! Between suspension and return, the answer occupies bytes 0 through 255. Clearing the answer flag restores every other low-memory byte, including saved cursors and loop frames. -/

structure Resumed (s : CPU.State) (m : MachineState) (line : List UInt8)
    (pc : Int64) (t : CPU.State) (u : MachineState) : Prop where
  here : Reader.Result s m pc t u
  low : ∀ i, 256 ≤ i → i < 65536 → t.read (.ofNat 64 i) = s.read (.ofNat 64 i)
  regs : ∀ r ∉ [XReg.X0,.X27,.X30], t.get r = s.get r
  bytes : bytesAt t 0 (line++[0])

theorem Resumed.keeps (h : Resumed s m line dst t u) (buf : bytesAt s i bs)
    (lo : 256 ≤ i) (hi : i+bs.length ≤ 65536) : bytesAt t i bs := by
  intro j lt
  rw [h.low _ (by omega) (by omega)]
  exact buf _ lt

theorem Resumed.live (h : Resumed s m line dst t u) (old : Live w env shadow pc s m) :
    Live w env shadow dst t u := by
  have work := old.stored
  refine ⟨old.saved.unchanged h.here.memory,?_,(h.regs _ (by decide)).trans old.limit,
    ⟨h.here.rep,h.here.base,h.here.stack,h.here.slot,⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩⟩
  refine ⟨work.capacity,(h.regs _ (by decide)).trans work.current,by rw [h.regs _ (by decide)];exact work.limit,
    h.keeps work.listing (by decide) ?_,h.keeps work.idle (by decide) (by decide),work.typed,?_⟩
  · rw [program_size];have := work.capacity;omega
  intro i kind
  apply h.keeps (work.values i kind)
  · cases kind <;> simp [Interactive.slot] <;> omega
  have typed := work.typed i kind
  cases eq : Interactive.scalar shadow i kind <;> rw [eq] at typed <;> cases typed <;>
    simp [Interactive.slot,valueBytes,littleEndian,Spec.Value.kind] <;> omega

theorem Resumed.frames {fs} (h : Resumed s m line dst t u) (stack : Frames.Represents w shadow fs s) :
    Frames.Represents w shadow fs t :=
  stack.preserve fun buf window => h.keeps buf (by omega) (by omega)

theorem low (flagged : v.mem = (s.write 876 flag).mem) (idle : bytesAt s 876 [0])
    (ok : LineOK line) (mem : t.mem = ((CPU.submit v line).write 876 0).mem)
    (i : Nat) (lo : 256 ≤ i) (hi : i < 65536) :
    t.read (.ofNat 64 i) = s.read (.ofNat 64 i) := by
  have same : t.read (.ofNat 64 i) = ((CPU.submit v line).write 876 0).read (.ofNat 64 i) := by
    rw [CPU.State.read,mem];rfl
  rw [same]
  by_cases eq : i = 876
  · subst i;rw [(bytesAt.cons.mp idle).1];simp [CPU.State.read,CPU.State.write]
  rw [show (876 : Word) = 876#64 by rfl,write_other _ (a:=876) (by decide) hi (Ne.symm eq),
    submit_preserves _ ok _ lo hi]
  have atFlag : v.read (.ofNat 64 i) = (s.write 876 flag).read (.ofNat 64 i) := by
    rw [CPU.State.read,flagged];rfl
  rw [atFlag,show (876 : Word) = 876#64 by rfl,write_other _ (a:=876) (by decide) hi (Ne.symm eq)]

theorem restored (h : Live w env shadow pc s m)
    (flagged : Frame (s.write 876 flag) v [.X30]) (prior : CPU.PreservesUpper m.data y.data)
    (ok : LineOK line) {a : MachineState} (sent : Transferred y line a)
    (fr : Frame ((CPU.submit v line).write 876 0) t [.X0,.X27])
    (rep : Block.Represents (located dst t) u)
    (high : CPU.PreservesUpper (checked a.data flag) u.data) :
    Resumed s m line dst t u := by
  have len : line.length ≤ 255 := ok.bound
  have lo := low flagged.mem h.stored.idle ok fr.mem
  refine ⟨⟨rep,?_,?_,?_,⟨fun i a b _ => lo i a b,?_⟩⟩,lo,?_,?_⟩
  · rw [high.base]
    change a.data.regs.X26 = _
    rw [sent.regs,prior.base,h.here.base]
  · rw [high.stack]
    change a.data.regs.SP = _
    rw [sent.regs,prior.stack]
    exact h.here.stack
  · rw [high.memory _ _ (by decide) (by decide)]
    exact High.read a.data 65936 262144
  · intro p n bound end' apart
    rw [high.memory _ _ bound end']
    have small : line.length < p.toNat := by omega
    exact (High.other (p:=65936) a.data 262144 _ (by decide) (by omega) apart.symm).trans
      ((sent.preserved _ _ small end').trans (prior.memory _ _ bound end'))
  · intro reg free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [fr.reg _ (by simp [free.1,free.2.1]),get_write,submit_get,flagged.reg _ (by simp [free.2.2]),get_write]
  · apply bytesAt.same _ fr.mem
    exact (input_bytes _ ok v).write (b:=0) (by simp;omega) (by decide : 876 < 65536) (.inr (by simp;omega))

/-! Split incoming answers at the mode check, before either answer parser reads a byte. -/

theorem submitted (h : Live w env shadow pc s m) (park : Parked s m flag y)
    (mode : flag = 1 ∨ flag = 2) (ok : LineOK line) (sent : Transferred y line u) (gas : Nat) :
    ∃ v, Block.Represents (located (destination flag) (reentry v line flag))
        ⟨checked u.data flag,destination flag⟩ ∧ Frame (s.write 876 flag) v [.X30] ∧
      Console.cycle .terminal (gas+6) (.running none u) =
        Console.cycle .terminal gas (.running none ⟨checked u.data flag,destination flag⟩) := by
  obtain ⟨v,rep,fr⟩ := park.state
  have slot : Zero.Mapped y.data 65936 :=
    ⟨_,(park.high.memory _ _ (by decide) (by decide)).trans h.here.slot⟩
  exact ⟨v,reentry_rep rep ok sent mode,fr,enter rep (park.high.base.trans h.here.base)
    (park.high.stack.trans h.here.stack) slot park.read mode ok sent gas⟩

private theorem clear (base : d.regs.X25 = 0) (slot : High.Mapped d 876) :
    Machine.cpu code.labels ⟨d,textpc%L.lineAnswer⟩ (opcode textpc%L.lineAnswer) =
      .ok ⟨Machine.transfer d 876 0,textpc%L.lineAnswer_4⟩ := by
  change Kraken.Effects.run 0 (d.store (.ofInt 64 ((d.regs.X25.toBitVec.take 64).signed + 876))
    (w := .W8) (0 : BitVec 8) (fun u => .done ⟨u,textpc%L.lineAnswer_4⟩)) = _
  rw [base]
  exact High.putByte slot (v:=0) (b:=0) rfl (fun u => .done ⟨u,textpc%L.lineAnswer_4⟩)

theorem lineAnswer (h : Live w env shadow pc s m) (park : Parked s m 2 y)
    (ok : LineOK line) (sent : Transferred y line u) (gas : Nat) :
    ∃ t a, Resumed s m line textpc%L.lineAnswer_4 t a ∧
      Console.cycle .terminal (gas+7) (.running none u) = Console.cycle .terminal gas (.running none a) := by
  obtain ⟨v,rep,fr,eq⟩ := submitted h park (.inr rfl) ok sent (gas+1)
  let d := checked u.data 2
  let z := reentry v line 2
  have data : CPU.DataRep z d := rep.state.data.pc z.pc
  have base : d.regs.X25 = 0 := UInt64.toBitVec_inj.mp ((data.vars .X25).trans rep.safe.base)
  have run := clear base ⟨_,data.mem _ (by decide)⟩
  have atLine : Block.Represents (located textpc%L.lineAnswer z) ⟨d,textpc%L.lineAnswer⟩ := rep
  have after := Zero.represents (dst:=textpc%L.lineAnswer_4) atLine (data.write 876 0) rfl
  have saved : Frame ((CPU.submit v line).write 876 0) (z.write 876 0) [.X0,.X27] := by
    refine ⟨rfl,fun r h => ?_⟩
    rw [get_write,get_write,show z.get r = ((CPU.submit v line).put .X0 2).get r from rfl,
      get_put,ite_eq_right (by simp at h;exact Ne.symm h.1)]
  exact ⟨_,_,restored h fr park.high ok sent saved after (Heap.upper (p:=876) (bs:=[0]) d (by decide)),
    eq.trans (Zero.internal gas atLine run)⟩

end GWBasic.Proofs.Text.Answer
