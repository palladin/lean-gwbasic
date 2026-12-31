import GWBasic.Proofs.Interactive.Input.Tokenize
import GWBasic.Proofs.Text.Answer.Numeric
import GWBasic.Proofs.Text.Frames.Memory
import GWBasic.Proofs.Text.NumericInput.Normalized
import GWBasic.Proofs.Text.Statement.Limits
import GWBasic.Proofs.Text.LineInput.Save

namespace GWBasic.Proofs.Text.NumericInput

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineState)
open Entry.Flow.Input (Intact Filtering normalized)
open Answer (Resumed)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t v : CPU.State} {m u y : MachineState}
  {pc dst : Int64} {gas i j reserve : Nat} {line : List UInt8}

/-! The numeric answer scanner may overwrite the editor buffer and packed answer. The saved program, targets and suspended frames lie in the interval between them. -/

structure Held (w : Spec.Workspace) (env : Runtime) (shadow : Spec.Workspace)
    (s : CPU.State) (dst : Int64) (t : CPU.State) (u : MachineState) : Prop where
  live : Live w env shadow dst t u
  intact : Intact s t
  zero : t.get .X13 = 0

theorem retained (h : Intact s t) : Control.Stack.Kept 0 s t := by
  refine ⟨?_,?_,?_⟩
  · intro j bytes buf room
    unfold Entry.Flow.Stack.base at room
    exact h.bytes buf (by omega) (by omega)
  · intro j lo hi
    have byte : bytesAt s j [s.read (.ofNat 64 j)] := bytesAt.cons.mpr ⟨rfl,bytesAt.nil⟩
    exact (bytesAt.cons.mp (h.bytes byte (by omega) (by simp;omega))).1
  · intro j bytes buf room
    unfold Entry.Flow.Stack.base at room
    exact h.bytes buf (by omega) (by omega)

theorem Held.advance (a : Held w env shadow s pc t u) (k : Intact t v)
    (zero : v.get .X13 = 0) (rep : Block.Represents (located dst v) y)
    (high : CPU.PreservesUpper u.data y.data) : Held w env shadow s dst v y :=
  ⟨(retained k).live (env:=env) a.live k.current k.limit rep high,a.intact.trans k,zero⟩

theorem Held.frames {fs} (a : Held w env shadow s pc t u)
    (h : Frames.Represents w shadow fs s) : Frames.Represents w shadow fs t :=
  h.preserve fun buf window => a.intact.bytes buf (by omega) (by omega)

/-! After clearing the INPUT flag, reset the column and normalize the entire reply. A rejected field branches directly to the retry handler. -/

section
open Answer
open Entry.Flow.Input.Extended
open Entry.Flow.Input (modeByte)

private theorem start (old : Live w env shadow pc s m)
    (h : Resumed s m line textpc%L.answerLine_16 t u) (ok : LineOK line) (gas : Nat) :
    ∃ v y, Held w env shadow s textpc%L.answerChar v y ∧ Filtering .start 0 line [] v ∧
      Console.cycle .terminal (gas+4) (.running none u) =
        Console.cycle .terminal gas (.running none y) := by
  let v := (((t.put .X13 0).put .X2 0).put .X3 0).put .X6 0
  have fr : Frame t v [.X13,.X2,.X3,.X6] := by unfold v; keep_registers
  have path : Control.Path.exec 4 textpc%L.answerLine_16 t =
      Control.Path.exec 0 textpc%L.answerChar v := by
    rw [Control.Path.more (textstep%L.answerLine_16 _),Control.Path.more (textstep%L.answerLine_20 _),
        Control.Path.more (textstep%L.answerLine_24 _),Control.Path.more (textstep%L.fieldStart _)]
  obtain ⟨y,rep,high,eq⟩ := Block.silent h.here.rep path gas
  have k : Intact s v :=
    ⟨fun buf lo hi => (h.keeps buf lo (by omega)).same fr.mem,
      (fr.reg _ (by decide)).trans (h.regs _ (by decide)),
      (fr.reg _ (by decide)).trans (h.regs _ (by decide))⟩
  refine ⟨v,y,⟨(h.live old).move fr rep high,k,?_⟩,⟨?_,Nat.le_refl _,h.bytes.same fr.mem,
    bytesAt.nil,?_,?_,?_⟩,eq⟩
  · simp [v,get_put]
  · rw [Nat.zero_add];exact ok.bound
  all_goals simp [v,get_put,modeByte]

inductive Filtered (w : Spec.Workspace) (env : Runtime) (shadow : Spec.Workspace) (s : CPU.State)
    (t : CPU.State) (u : MachineState) : Option (List UInt8) → Prop where
  | retry : Held w env shadow s textpc%L.redoInput t u → Filtered w env shadow s t u none
  | scan {xs} : Held w env shadow s textpc%L.scanPlain t u → Entry.Flow.Input.Row xs t →
      Filtered w env shadow s t u (some xs)

theorem filterAnswer (old : Live w env shadow pc s m)
    (h : Resumed s m line textpc%L.answerLine_16 t u) (ok : LineOK line)
    (enough : reserve+31+27*line.length ≤ gas) :
    ∃ g v y, reserve ≤ g ∧ Filtered w env shadow s v y (normalized .start line) ∧
      Console.cycle .terminal gas (.running none u) = Console.cycle .terminal g (.running none y) := by
  obtain ⟨k,rfl⟩ := splitGas gas 4
  obtain ⟨a,b,here,row,step⟩ := start old h ok k
  obtain ⟨g,v,left,keep,path⟩ := Entry.Flow.Input.Extended.filter row ok
    (by omega : reserve+27+27*line.length ≤ k)
  have zero := (keep.regs .X13 (by decide)).trans here.zero
  cases eq : normalized .start line with
  | none =>
    rw [eq] at path
    change exec _ _ _ = exec _ _ _ at path
    have last := Block.exit (region:=region) (pc:=textpc%L.redoInput) (by decide +kernel) g v
    obtain ⟨y,rep,high,_,run⟩ := Block.reaches here.live.here.rep (path.trans last)
    exact ⟨g,v,y,left,.retry (here.advance keep.intact zero rep high),step.trans run⟩
  | some xs =>
    rw [eq] at path
    obtain ⟨p,ready⟩ := path
    rw [List.nil_append] at ready
    have last := Block.exit (region:=region) (pc:=textpc%L.scanPlain) (by decide +kernel) g v
    obtain ⟨y,rep,high,_,run⟩ := Block.reaches here.live.here.rep (p.trans last)
    exact ⟨g,v,y,left,.scan (here.advance keep.intact zero rep high) ready,step.trans run⟩

end

/-! Scan the normalized response with the text keyword table. The packed answer is independent of the suspended command, even in direct mode. -/

section
open Entry.Flow (packed size)
open Entry.Flow.Input.Extended.Scanner (beginScan finishScan)
open Entry.Scan.Extended (region)
open Entry.Reader (chars)
open Spec.Tokenizer (scanLine)
open Control (Tokens)
open Record (unpack)
open Spec (Code)

variable {xs : Code}

structure Data (xs : Code) (v : CPU.State) : Prop where
  source : Normalized xs
  bound : size xs ≤ 1275
  bytes : bytesAt v 63240 (packed xs ++ [0])

theorem scanned (h : Held w env shadow s textpc%L.scanPlain t u) (row : Entry.Flow.Input.Row line t)
    (ok : LineOK line) (no : 32 ∉ line) (enough : reserve+784000 ≤ gas) :
    ∃ g v y xs, reserve ≤ g ∧ Held w env shadow s textpc%L.answerReady_12 v y ∧
      Data xs v ∧ unpack xs = (scanLine (chars line) Spec.textKeywords).1 ∧
      Console.cycle .terminal gas (.running none u) =
        output (warnings (scanLine (chars line) Spec.textKeywords).2)
          (Console.cycle .terminal g (.running none y)) := by
  let r : Row := ⟨65534,line,ok⟩
  have tokens : Tokens r.encoded.body := by
    refine ⟨Record.pack_ok _ _ ?_,Statement.valid r⟩
    intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    rw [Entry.Store.Printable,Entry.Reader.char_code]
    exact ok.printable b hb
  have same : scanLine (chars line) Spec.textKeywords =
      scanLine.loop Spec.textKeywords line.length false (chars line) := by
    simp only [scanLine,Entry.Flow.Input.trimmed no,show (chars line).length = line.length by simp [chars]]
  have lim : t.get .X11 = .ofNat 64 (1024+Spec.used shadow.lines) := by
    rw [h.live.limit,← program_size]
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨a,step,tape⟩ := beginScan row ok h.live.stored lim h.zero 0
  obtain ⟨b,rep,high,began⟩ := Block.silent h.live.here.rep step j
  have len : line.length ≤ 255 := ok.bound
  obtain ⟨i,k,c,mode,ready,left,run⟩ := Entry.Scan.Extended.loop line.length (Nat.le_refl _) tape
    (by unfold Entry.Scan.allowance; omega : reserve+6+4+Entry.Scan.allowance line ≤ j)
  rw [repeat_warning] at run
  unfold Entry.Scan.Extended.exec at run
  rw [Block.exit (region:=region) (pc:=textpc%L.scanned) (by decide +kernel)] at run
  obtain ⟨d,state,more,_,path⟩ := Block.emits rep run
  have bytes : packed r.encoded.body = stream line.length false (chars line) := Record.pack_bytes ..
  rw [← bytes] at ready
  obtain ⟨g,rfl⟩ := splitGas k 6
  obtain ⟨v,last,keep,zero,mem⟩ := finishScan h.live.stored lim ready 0
  obtain ⟨y,atEnd,upper,final⟩ := Block.silent state last g
  refine ⟨g,v,y,r.encoded.body,by omega,h.advance keep zero atEnd (high.trans (more.trans upper)),
    ⟨normalizedRow r no tokens,Statement.code_bound r,mem⟩,by rw [same];exact Record.row r,?_⟩
  rw [same,began,path,final]

end

/-! The six bytes at 890 identify the original INPUT statement. The two bytes at 896 locate its first target. Both survive the keyboard editor and the numeric scanner. -/

open Entry.Flow (packed)
open Entry.Flow.Stack (savedBytes word)
open Entry.Flow renaming address → positionOf
open Control (SourceAt Tail)
open Spec (Code spaces Request)
open Statement (Fragment Cursor)
open Expression (Input args rest)
open Entry.Store.Extended (CodeOK)
open Entry (encoded)

variable {xs ys : Code} {req : Request} {r : Fragment} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat}

def parsed (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  Spec.inputRequest (args (spaces xs)) ⟨loc,rest (spaces xs),lines⟩

structure Checkpoint (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (xs : Code) (s : CPU.State) : Prop where
  ok : CodeOK r.encoded.body
  start : Statement.normalized r = .keyword .input :: xs
  atSite : ∃ addr, Frames.Site w shadow r s loc lines last addr ∧
    bytesAt s 890 (savedBytes (positionOf last (.keyword .input :: xs)) addr (loc.getD 0))

theorem Checkpoint.keep (h : Checkpoint w shadow r loc lines last xs s) (k : Frames.Keep s t 896) :
    Checkpoint w shadow r loc lines last xs t := by
  obtain ⟨addr,site,mem⟩ := h.atSite
  exact ⟨h.ok,h.start,addr,k.site site,k mem (.inl ⟨by decide,Nat.le_refl _⟩)⟩

theorem Checkpoint.same (h : Checkpoint w shadow r loc lines last xs s) (mem : t.mem = s.mem) :
    Checkpoint w shadow r loc lines last xs t := h.keep fun buf _ => buf.same mem

structure Targets (r : Fragment) (last : Nat) (req : Request) (ys : Code) (s : CPU.State) : Prop where
  input : Input r ys
  pointer : bytesAt s 896 (word (positionOf last ys))
  names : Spec.targets (args ys) = some req.names
  tail : rest ys = req.resume.body

theorem Targets.same (h : Targets r last req ys s) (mem : t.mem = s.mem) :
    Targets r last req ys t :=
  ⟨h.input,h.pointer.same mem,h.names,h.tail⟩

structure RequestAt (w shadow : Spec.Workspace) (r : Fragment) (last : Nat)
    (req : Request) (xs ys : Code) (s : CPU.State) : Prop where
  checkpoint : Checkpoint w shadow r req.resume.line req.resume.following last xs s
  request : parsed req.resume.line req.resume.following xs = some req
  targets : Targets r last req ys s

theorem RequestAt.keep (h : RequestAt w shadow r last req xs ys s) (k : Frames.Keep s t 898) :
    RequestAt w shadow r last req xs ys t :=
  ⟨h.checkpoint.keep (k.lower (by decide)),h.request,
    h.targets.input,k h.targets.pointer (.inl ⟨by decide,Nat.le_refl _⟩),h.targets.names,h.targets.tail⟩

theorem RequestAt.same (h : RequestAt w shadow r last req xs ys s) (mem : t.mem = s.mem) :
    RequestAt w shadow r last req xs ys t := h.keep fun buf _ => buf.same mem

theorem RequestAt.scan (h : RequestAt w shadow r last req xs ys s) (kept : Intact s t) :
    RequestAt w shadow r last req xs ys t :=
  h.keep fun buf range => kept.bytes buf (by omega) (by omega)

theorem restore {call : Int64} (h : Live w env shadow pc s m)
    (stack : Frames.Represents w shadow env.stack s) (zero : s.get .X13 = 0)
    (saved : Checkpoint w shadow r loc lines last xs s)
    (mov : Block.atInstruction pc s = .ok (.internal,located call (s.put .X8 888)))
    (bl : Block.atInstruction call (s.put .X8 888) = .ok (.internal,located textpc%L.restoreFrame
      ((s.put .X8 888).put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (first : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (second : call ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ t.mem = s.mem ∧ SourceAt w shadow r t loc lines last ∧
      Active w env.reset shadow loc lines dst t u ∧ Cursor last (packed (.keyword .input :: xs)) t ∧
      Console.cycle .terminal (gas+31) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have fr : Frame s (s.put .X8 888) [.X8] := Frame.refl.put (by decide)
  obtain ⟨b,step,rep,kept⟩ := Block.single h.here.rep first mov
  obtain ⟨addr,site,mem⟩ := (saved.same fr.mem).atSite
  have suf := Tail.start saved.ok
  rw [saved.start] at suf
  obtain ⟨g,t,u,left,same,src,a,cur,_,eq⟩ := Control.Stack.restoreAt (env:=env.reset) (h.move fr rep kept)
    (stack.same fr.mem) ((fr.reg _ (by decide)).trans zero) site suf.suffix (i:=888) mem
    (by simp [get_put]) (by decide) bl gas second
  exact ⟨g,t,u,left,same.trans fr.mem,src,a,cur,(Statement.internal_cycle step _).trans eq⟩

end GWBasic.Proofs.Text.NumericInput
