import GWBasic.Proofs.Text.Control.Location
import GWBasic.Proofs.Text.Control.Prompt
import GWBasic.Proofs.Text.Statement.Error
import GWBasic.Proofs.Text.Relation
import GWBasic.Proofs.Interactive.Control.Report

/-! A diagnostic starts a new row if needed. The location printer reads
the caller's mode and line number before returning to the prompt. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq splitGas transfer encoded map_output)
open Interactive.Entry.Extended.Diagnostic
open Interactive.Entry.Flow (output_append)
open Kraken.AArch64 (MachineState XReg)

open Interactive.Entry.Display (margin start_spec)
open Interactive.Entry.Flow (whereAt ending)

structure Signal (pc : Int64) (msg : List UInt8) (valid : Word → Prop := fun _ => True) : Prop where
  run : ∀ (s : CPU.State) (gas col : Nat), col ≤ 80 → s.get .X13 = .ofNat 64 col → valid (s.get .X24) →
    ∃ g t, gas ≤ g ∧ Frame s t Location.changes ∧
      exec (gas+16+3*msg.length) pc s =
        output (margin col) (output msg (exec g textpc%L.location t))

theorem announce {pc next start last : Int64} {msg : List UInt8}
    (call : ∀ gas s, exec (gas+1) pc s =
      exec gas textpc%L.startLine (s.put .X30 next.toUInt64.toBitVec))
    (notice : ∀ gas s, exec (gas+1) next s =
      exec gas textpc%L.device_diagnostic (s.put .X30 start.toUInt64.toBitVec))
    (text : Message start last msg)
    {s : CPU.State} {col : Nat} (bound : col ≤ 80) (column : s.get .X13 = .ofNat 64 col) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t Location.changes ∧
      exec (gas+14+3*msg.length) pc s =
        output (margin col) (output msg (exec g last t)) := by
  obtain ⟨k,a,lo,begin,fr,_⟩ :=
    Interactive.Entry.Display.Extended.startCall next (gas+2+3*msg.length) bound column
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3*msg.length+2 := ⟨k-(3*msg.length+2),by omega⟩
  let v := a.put .X30 start.toUInt64.toBitVec
  have pre : exec (j+3*msg.length+2) next a = exec (j+3*msg.length) start v := by
    rw [notice,more (textstep%L.device_diagnostic _),CPU.returnPC,get_put,ite_eq_left rfl]
  have keep : Frame s v Location.changes := (fr.weaken (by decide)).put (by decide)
  obtain ⟨t,same,path⟩ := text.frame v j
  refine ⟨j,t,by omega,keep.trans (same.weaken (by decide)),?_⟩
  rw [show gas+14+3*msg.length = gas+2+3*msg.length+11+1 by omega,call,begin,pre,path]

theorem signal {pc next start last : Int64} {msg : List UInt8}
    (call : ∀ gas s, exec (gas+1) pc s =
      exec gas textpc%L.startLine (s.put .X30 next.toUInt64.toBitVec))
    (notice : ∀ gas s, exec (gas+1) next s =
      exec gas textpc%L.device_diagnostic (s.put .X30 start.toUInt64.toBitVec))
    (text : Message start last msg)
    (endMsg : ∀ gas s, exec (gas+1) last s = exec gas textpc%L.location s) :
    Signal pc msg := by
  constructor
  intro s gas col bound column _
  obtain ⟨k,t,lo,fr,path⟩ := announce call notice text bound column (gas+2)
  obtain ⟨g,rfl⟩ := splitGas k 1
  refine ⟨g,t,by omega,fr,?_⟩
  rw [show gas+16 = gas+2+14 by omega,path,endMsg]

theorem signal_syntax : Signal textpc%L.syntax (encoded "Syntax error") (· = 0) := by
  constructor
  intro s gas col bound column mode
  obtain ⟨k,a,lo,fr,path⟩ := announce (pc := textpc%L.syntax) (next := textpc%L.syntax_4)
    (fun _ s => more (textstep%L.syntax s)) (fun _ s => more (textstep%L.syntax_4 s))
    syntax_message bound column (gas+2)
  obtain ⟨g,rfl⟩ := splitGas k 2
  refine ⟨g,_,by omega,fr.cmp (r := .X24) (v := 1),?_⟩
  rw [more (textstep%L.syntax_104 _),more (textstep%L.syntax_108 _),compared_eq,fr.reg _ (by decide),
    mode,ite_eq_left (by decide)] at path
  exact path

theorem signal_break : Signal textpc%L.break (encoded "Break") :=
  signal (next := textpc%L.break_4) (start := textpc%L.break_8) (last := textpc%L.break_48)
    (fun _ s => more (textstep%Statement.L.break s)) (fun _ s => more (textstep%Statement.L.break_4 s))
    (by emit_text_bytes) (fun _ s => more (textstep%Statement.L.break_48 s))

theorem signal_undefined : Signal textpc%L.undefinedLine (encoded "Undefined line number") :=
  signal (next := textpc%L.undefinedLine_4) (start := textpc%L.undefinedLine_8)
    (last := textpc%L.undefinedLine_176)
    (fun _ s => more (textstep%L.undefinedLine s)) (fun _ s => more (textstep%L.undefinedLine_4 s))
    undefinedLine_message (fun _ s => more (textstep%L.undefinedLine_176 s))

variable {w packed : Spec.Workspace} {env : Spec.Environment} {pc : Int64} {n gas : Nat}
  {s : CPU.State} {m : MachineState} {P : Invariant}


variable {loc : Option Nat} {t : CPU.State}

theorem LocationAt.keep (h : LocationAt s loc)
    (mode : t.get .X24 = s.get .X24) (num : t.get .X12 = s.get .X12) : LocationAt t loc := by
  cases h with
  | direct zero => exact .direct (mode.trans zero)
  | stored one value small => exact .stored (mode.trans one) (num.trans value) small

theorem LocationAt.finish (site : LocationAt s loc) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t Location.changes ∧ t.get .X13 = 0 ∧
      exec (gas+102) textpc%L.location s =
        output (encoded (whereAt loc)) (output [13,10] (exec g textpc%L.ok t)) := by
  cases site with
  | stored mode value small =>
    obtain ⟨g,t,lo,fr,zero,path⟩ := Location.stored (s := s) (by rw [mode];decide) small value gas
    refine ⟨g,t,lo,fr,zero,?_⟩
    change _ = output (encoded (" in " ++ toString _)) _
    rw [Interactive.Entry.encoded_append,←output_append,List.append_assoc]
    exact path
  | direct mode =>
    let a := compared s .X24 0
    have eq : a.equal = true := beq_iff_eq.mpr mode
    obtain ⟨u,last,zero,ending⟩ := Location.newline a (gas+90)
    refine ⟨gas+90,u,by omega,Frame.refl.cmp.trans last,zero,?_⟩
    rw [more (textstep%L.location _),more (textstep%L.location_4 _),eq,ite_eq_left (by decide)]
    exact ending

theorem Signal.showText {sp col} {valid : Word → Prop} {msg : String} (code : Signal pc (encoded msg) valid)
    (live : Live w env packed pc s m sp)
    (site : LocationAt s loc) (bound : col ≤ 80) (column : s.get .X13 = .ofNat 64 col)
    (enough : 148 + 3*(encoded msg).length ≤ gas) (permit : valid (s.get .X24) := by trivial) :
    Matches (Related P) (Spec.Session.lift env
      (Spec.startLine col (Spec.emit msg (Spec.emit (whereAt loc) (ending w)))))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ : ∃ k, gas = k+102+16+3*(encoded msg).length :=
    ⟨gas-(118+3*(encoded msg).length),by omega⟩
  obtain ⟨l,t,lo,fr,begin⟩ := code.run s (k+102) col bound column permit
  obtain ⟨j,rfl⟩ := splitGas l 102
  have moved := site.keep (fr.reg (t:=t) .X24 (by decide)) (fr.reg .X12 (by decide))
  obtain ⟨g,u,ge,last,zero,ending⟩ := moved.finish j
  rw [ending,←output_append,←output_append,←output_append] at begin
  obtain ⟨b,here,shown⟩ := Reader.emit_message live.here (by decide +kernel) begin
  have kept := fr.trans last
  have limit := (kept.reg _ (by decide)).trans live.limit
  have ready : Live w env packed textpc%L.ok u b sp :=
    ⟨live.saved.unchanged here.memory,
     transfer live.stored kept.mem (kept.reg _ (by decide)) (by rw [←program_size];exact limit),limit,
     ⟨here.rep,here.base,here.stack,here.slot,⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩⟩
  have normal : u.get .X24 ≠ 2#64 := by
    rw [kept.reg _ (by decide)]
    cases site with
    | direct mode | stored mode _ _ => rw [mode];decide
  have returned := prompt ready zero normal (gas := g) (by omega)
  rw [shown,start_spec]
  change Matches _ (mapNext _ (output (margin col) (output (encoded msg)
    (output (encoded (whereAt loc)) (output [13,10] (Spec.emit "Ok\r\n" (Spec.accept w))))))) _
  rw [map_output,map_output,map_output,map_output,output_append,output_append,output_append]
  exact Interactive.Entry.output_match _ (Interactive.Entry.output_match _ (Interactive.Entry.output_match _
    (Interactive.Entry.output_match _ returned.matches)))

theorem Signal.reportAt {sp} {d : Spec.Diagnostic} {valid : Word → Prop}
    (code : Signal pc (encoded d.text) valid) (state : Spec.State)
    (plain : d ≠ .syntaxError ∨ loc = none) (live : Live state.work env packed pc s m sp)
    (site : LocationAt s loc) (bound : state.column ≤ 80) (column : s.get .X13 = .ofNat 64 state.column)
    (enough : 211 ≤ gas) (permit : valid (s.get .X24) := by trivial) :
    Matches (Related P) (Spec.Session.lift env (Spec.report .terminal state loc d))
      (Console.cycle .terminal gas (.running none m)) := by
  rw [Interactive.Entry.Flow.report_spec _ _ _ plain]
  have len : (encoded d.text).length ≤ 21 := Interactive.Entry.Flow.textLength d
  exact code.showText live site bound column (by omega) permit

end GWBasic.Proofs.Text.Control
