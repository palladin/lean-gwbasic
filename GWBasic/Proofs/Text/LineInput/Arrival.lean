import GWBasic.Proofs.Text.LineInput.Loop
import GWBasic.Proofs.Text.Answer.Start
import GWBasic.Proofs.Text.Frames.Restore
import GWBasic.Proofs.Text.Terminal.Word

namespace GWBasic.Proofs.Text.LineInput

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame get_put splitGas Writes)
open Kraken.AArch64 (MachineData MachineState XReg)
open Spec (Code Symbol Binding)
open Statement (Fragment Cursor)
open Expression (Input args rest)
open Expression.Temps (Count At)
open Expression.Symbols
open Interactive.Entry.Flow (size)
open Spec.Session (perform lift)
open Interactive.Entry.Store.Extended (CodeOK)
open Entry.Flow.Assignment (regs)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {pc dst : Int64} {loc : Option Nat} {lines : List Spec.Line}
  {gas n i j a last : Nat} {b : UInt8} {p q : Word} {xs : Code} {r : Fragment} {P : Invariant}
  {pending : Spec.Pending} {bs : List UInt8} {reg : XReg} {line : List UInt8} {v : CPU.State}
  {y : MachineState} {sym : Symbol} {ix : List Nat} {row : Binding} {pos addr : Nat}
  {prompt : String}

/-! Publish the length after copying the characters. The resulting byte layout is the same one used by a string assignment. -/

def text (line : List UInt8) : String := String.ofList (line.map (Char.ofNat ·.toNat))

private theorem latin (b : UInt8) : (Char.ofNat b.toNat).toNat = b.toNat :=
  (by decide +kernel : ∀ b : UInt8, (Char.ofNat b.toNat).toNat = b.toNat) b

theorem typed (kind : sym.kind = none) (ok : LineOK line) : Assignment.Typed sym (.str (text line)) := by
  refine .text kind ?_ ?_
  · simpa [text] using (show line.length ≤ 255 from ok.bound)
  intro c mem
  simp only [text,String.toList_ofList,List.mem_map] at mem
  obtain ⟨b,mem,rfl⟩ := mem
  rw [latin];exact Nat.le_trans (ok.printable b mem).2 (by decide)

theorem bytes (line : List UInt8) : Assignment.payload (.str (text line)) = line.length.toUInt8 :: line := by
  simp [Assignment.payload,text,Variables.chars,List.map_map,Function.comp_def,latin]

theorem lengthByte (h : At n textpc%L.lineReady s m) (ptr : s.get .X19 = .ofNat 64 pos)
    (len : s.get .X20 = .ofNat 64 i) (fit : pos < 65536) (short : i ≤ 255) (gas : Nat) :
    ∃ u, At n textpc%L.lineReady_4 (s.write (.ofNat 64 pos) i.toUInt8) u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have rep : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have value : CPU.byte (s.get .X20) = i.toUInt8 := by
    rw [len,Entry.Packed.byte_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have run := Expression.Temps.storeByte (pc:=textpc%L.lineReady) (base:=.X19) (off:=0) rep
    (p:=.ofNat 64 pos) (by rw [ptr];exact BitVec.add_zero _) value ⟨_,Heap.single rep fit rfl⟩
  have updated := Heap.data rep (p:=pos) (Writes.byte i.toUInt8) fit ⟨rfl,rfl,rfl⟩
  have kept := Heap.upper (bs:=[i.toUInt8]) (p:=pos) m.data fit
  exact ⟨_,⟨Zero.represents (dst:=textpc%L.lineReady_4) h.rep updated rfl,h.area.upper kept⟩,
    kept,Zero.internal gas h.rep run⟩

theorem copy (h : At n textpc%L.lineByte s m) (src : bytesAt s 0 (line++[0])) (ok : LineOK line)
    (dst : s.get .X19 = .ofNat 64 pos) (idx : s.get .X20 = 0)
    (lo : 1024 ≤ pos) (fit : pos+256 ≤ 65536) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Writes s t pos (Assignment.payload (.str (text line))) regs ∧
      At n textpc%L.lineReady_4 t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+6*line.length+3) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have bound : line.length ≤ 255 := ok.bound
  obtain ⟨k,q,a,left,wr,ha,ptr,len,ka,ea⟩ := loop (i:=0) h src dst idx lo fit (by omega) ok.printable (gas+1)
  rw [Nat.zero_add] at len
  obtain ⟨g,rfl⟩ := splitGas k 1
  obtain ⟨u,last,ku,eu⟩ := lengthByte ha ptr len (by omega) bound g
  rw [bytes,show gas+6*line.length+3 = gas+1+6*line.length+2 by omega,ea,eu]
  exact ⟨g,_,_,by omega,prepend wr (by omega) _,last,ka.trans ku,rfl⟩

/-! A suspended statement keeps a compact cursor at byte 890. This cursor may point to a trailing syntax error, as well as a valid statement delimiter. -/

section
open Entry.Flow.Stack (savedBytes)
open Entry.Flow renaming address → positionOf
open Answer (Resumed)

structure Checkpoint (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (xs : Code) (s : CPU.State) : Prop where
  ok : CodeOK r.encoded.body
  input : Input r xs
  atSite : ∃ addr, Frames.Site w shadow r s loc lines last addr ∧
    bytesAt s 890 (savedBytes (positionOf last xs) addr (loc.getD 0))

theorem Checkpoint.keep (h : Checkpoint w shadow r loc lines last xs s) (k : Frames.Keep s t 896) :
    Checkpoint w shadow r loc lines last xs t := by
  obtain ⟨addr,site,mem⟩ := h.atSite
  exact ⟨h.ok,h.input,addr,k.site site,k mem (.inl ⟨by decide,by change 890+6 ≤ 896;decide⟩)⟩

theorem Checkpoint.same (h : Checkpoint w shadow r loc lines last xs s) (mem : t.mem = s.mem) :
    Checkpoint w shadow r loc lines last xs t := h.keep fun buf _ => buf.same mem

theorem reenter (h : Active w env shadow loc lines pc s m) (res : Resumed s m line dst t u)
    (ch : Checkpoint w shadow r loc lines last xs s) (count : Count m.data n) (slot : HasWord m.data 66024 pos) :
    Active w env shadow loc lines dst t u ∧ Checkpoint w shadow r loc lines last xs t ∧
      Count u.data n ∧ HasWord u.data 66024 pos := by
  refine ⟨⟨res.live h.toLive,h.origin.keep (res.regs _ (by decide)) (res.regs _ (by decide)) (res.regs _ (by decide)),
    (res.regs _ (by decide)).trans h.column,res.frames h.frames⟩,ch.keep ?_,?_,?_⟩
  · intro j bs buf range
    exact res.keeps buf (by omega) (by omega)
  · exact (res.here.memory.high _ _ (by decide) (by decide) (by decide)).trans count
  · exact (res.here.memory.high _ _ (by decide) (by decide) (by decide)).trans slot

verify_text L.lineAnswer_8 .. L.lineAnswer_12

theorem target (h : Active w env shadow loc lines textpc%L.lineAnswer_4 s m)
    (slot : HasWord m.data 66024 pos) (gas : Nat) :
    ∃ t u, Frame s t [.X19,.X20] ∧ Active w env shadow loc lines textpc%L.lineByte t u ∧
      t.get .X19 = .ofNat 64 pos ∧ t.get .X20 = 0 ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,ha,ka,ea⟩ := Terminal.loadWord h .X19 488 (i:=pos) slot (gas+2)
  obtain ⟨b,hb,kb,eb⟩ := ha.advance (rs:=[.X19]) (Frame.refl.put (by decide)) (textstep%L.lineAnswer_8 _) (gas+1)
  have zero : (s.put .X19 (.ofNat 64 pos)).get .X25 = 0#64 := ha.here.rep.safe.base
  rw [zero,BitVec.zero_add,BitVec.shiftLeft_zero,get_put,ite_eq_left rfl] at hb
  obtain ⟨c,hc,kc,ec⟩ := hb.advance (rs:=[.X20]) (Frame.refl.put (by decide)) (textstep%L.lineAnswer_12 _) gas
  exact ⟨_,_,by keep_registers,hc,by simp [get_put],by simp [get_put],ka.trans (kb.trans kc),ea.trans (eb.trans ec)⟩

end

/-! A successful answer resets the print column and restores the original cursor. Only then does afterStatement check for extra input after the target. -/

verify_text L.lineReady_4 .. L.lineReady_16

theorem restore (h : Active w env shadow loc lines textpc%L.lineReady_4 s m)
    (ch : Checkpoint w shadow r loc lines last xs s) (pending : Spec.Pending) (enough : 2000039 ≤ gas) :
    Matches (Related P) (Evaluation.finish loc lines (rest xs) env (env.reset.state w pending) (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 32
  let a := s.put .X13 0
  have fa : Frame s a [.X13] := Frame.refl.put (by decide)
  obtain ⟨b,step,rep,kept⟩ := Block.single h.here.rep (by change textpc%L.lineReady_4 ≠ ImageIndex.pollPC;decide +kernel) (textstep%L.lineReady_4 s)
  have reset : Active w env.reset shadow loc lines textpc%L.lineReady_8 a b :=
    ⟨h.toLive.move fa rep kept,h.origin.keep (fa.reg _ (by decide)) (fa.reg _ (by decide)) (fa.reg _ (by decide)),
     by simp [a,get_put,Runtime.reset,Runtime.move],h.frames.same fa.mem⟩
  let q := a.put .X8 888
  have fq : Frame a q [.X8] := Frame.refl.put (by decide)
  obtain ⟨c,hc,_,ec⟩ := reset.advance fq (textstep%L.lineReady_8 a) (k+30)
  obtain ⟨addr,site,mem⟩ := (ch.same (fq.mem.trans fa.mem)).atSite
  obtain ⟨g,t,u,le,_,src,next,cur,_,eq⟩ :=
    Control.Stack.restoreAt (env:=env.reset) hc.toLive hc.frames hc.column site ch.input.suffix (i:=888) mem
      (by simp [q,get_put]) (by decide) (dst:=textpc%L.lineReady_16) (textstep%L.lineReady_12 q) k
  obtain ⟨j,rfl⟩ := splitGas g 1
  obtain ⟨z,hz,_,ez⟩ := next.advance (rs:=[]) Frame.refl (textstep%L.lineReady_16 _) j
  rw [Statement.internal_cycle step (k+31),ec,eq,ez]
  exact Evaluation.finishStatement ch.ok ch.input.toTail ch.input.aligned src hz cur pending (by omega)

theorem updated (h : Active w env shadow loc lines pc s m) (ch : Checkpoint w shadow r loc lines last xs s)
    (chosen : Expression.Symbols.Selected env sym ix row j pos) (kind : sym.kind = none) (ok : LineOK line)
    (wr : Writes s t pos (Assignment.payload (.str (text line))) regs)
    (after : At n dst t u) (high : CPU.PreservesUpper m.data u.data) :
    Active w (Assignment.update env row j (.str (text line))) shadow loc lines dst t u ∧
      Checkpoint w shadow r loc lines last xs t := by
  have value := typed kind ok
  have len := value.length
  obtain ⟨lo,hi⟩ := Assignment.namedRange chosen h.saved.fits
  have keep : Frames.Keep s t 896 := by
    intro a bs buf whereAt
    unfold Heap.floor at lo
    exact wr.preserve (by omega) buf (by omega) (by omega)
  have st := Assignment.stored h.stored lo h.saved.table value wr hi
  have mem := Assignment.named chosen h.saved value wr after high
  have live : Live w (Assignment.update env row j (.str (text line))) shadow dst t u :=
    ⟨mem,st,(wr.reg _ (by decide)).trans h.limit,after.rep,after.area.base,high.stack.trans h.here.stack,
      (high.memory _ _ (by decide) (by decide)).trans h.here.slot,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  exact ⟨⟨live,h.origin.keep (wr.reg _ (by decide)) (wr.reg _ (by decide)) (wr.reg _ (by decide)),
    (wr.reg _ (by decide)).trans h.column,h.frames.preserve fun buf window => keep buf (by omega)⟩,ch.keep keep⟩

/-! A LINE INPUT answer is related to an arbitrary editor submission. It writes one string, then either advances or reports a trailing syntax error. -/

open Answer (Parked)

def context (env : Spec.Environment) (st : Spec.State) (prompt : String) (sym : Symbol) (ix : List Nat)
    (next : Spec.Cursor) (trailing : Bool) (e : Spec.Keyboard.State) : Spec.Session.Context :=
  {env,state := .answer e st ⟨prompt,[],next⟩,lineInput := some (sym,ix,next,trailing)}

inductive Arrival : Invariant where
  | answer {w env shadow loc lines r last xs s m n sym ix row j pos y line u pending prompt : _}
      (h : Active w env shadow loc lines textpc%L.lineWait_4 s m)
      (ch : Checkpoint w shadow r loc lines last xs s)
      (count : Count m.data n) (slot : HasWord m.data 66024 pos)
      (chosen : Expression.Symbols.Selected env sym ix row j pos)
      (array : sym.scalar ix = none) (kind : sym.kind = none)
      (park : Parked s m 2 y) (ok : LineOK line) (sent : Transferred y line u) :
      Arrival (context env (env.state w pending) prompt sym ix ⟨loc,rest xs,lines⟩
        (!(args xs).isEmpty) ⟨.ready,line⟩) none u

def Includes (P : Invariant) := ∀ {s c m}, Arrival s c m → P s c m

theorem submit (chosen : Expression.Symbols.Selected env sym ix row j pos)
    (array : sym.scalar ix = none) (kind : sym.kind = none) :
    Spec.Session.transition .terminal (context env (env.state w pending) prompt sym ix
      ⟨loc,rest xs,lines⟩ (!(args xs).isEmpty) ⟨.ready,line⟩) =
    let next := Assignment.update env row j (.str (text line))
    Evaluation.finish loc lines (rest xs) next (next.reset.state w pending) (args xs) := by
  let done : Action.Done Spec.Workspace := fun e st work =>
    let final := {st with work,column := 0}
    lift e (if !(args xs).isEmpty then Spec.report .terminal final loc .syntaxError
            else Spec.advance .terminal final ⟨loc,rest xs,lines⟩)
  change perform .terminal (env.state w pending) loc env (Spec.Action.store w sym ix (.str (text line))) done = _
  rw [Assignment.storeEq,Action.bind,Symbol.coerce,kind]
  change perform .terminal (env.state w pending) loc env (Assignment.put w sym ix (.str (text line))) done = _
  rw [Assignment.putNamed array chosen]
  unfold done
  cases args xs <;> rfl

theorem correct {ctx c} (a : Arrival ctx c u) :
    Matches (Related P) (Spec.Session.transition .terminal ctx)
      (Console.cycle .terminal Console.statementSlice (.running c u)) := by
  cases a with
  | @answer w env shadow loc lines r last xs s m n sym ix row j pos y line u pending prompt
      h ch count slot chosen array kind park ok sent =>
    have len : line.length ≤ 255 := ok.bound
    have enough : 2001600 ≤ Console.statementSlice := by decide
    obtain ⟨lo,hi⟩ := Assignment.namedRange chosen h.saved.fits
    unfold Heap.floor at lo
    rw [Symbol.size,kind] at hi
    change pos+256 ≤ 61324 at hi
    obtain ⟨g,fuel⟩ := splitGas Console.statementSlice (6*line.length+13)
    obtain ⟨v,a,res,ea⟩ := Answer.lineAnswer h.toLive park ok sent (g+6*line.length+6)
    obtain ⟨ha,saved,cnt,ptr⟩ := reenter h res ch count slot
    obtain ⟨q,b,fr,hb,dst,idx,kb,eb⟩ := target ha ptr (g+6*line.length+3)
    have start : At n textpc%L.lineByte q b :=
      ⟨hb.here.rep,(Expression.Temps.Area.live ha cnt).upper kb⟩
    obtain ⟨k,t,d,left,wr,hd,kd,ed⟩ := copy start (res.bytes.same fr.mem) ok dst idx (by omega) (by omega) g
    obtain ⟨after,checkpoint⟩ := updated hb (saved.same fr.mem) chosen kind ok wr hd kd
    rw [submit chosen array kind,show Console.statementSlice = g+6*line.length+6+7 by omega,ea,eb,ed]
    exact restore after checkpoint pending (by omega)

end GWBasic.Proofs.Text.LineInput
