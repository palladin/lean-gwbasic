import GWBasic.Proofs.Text.NumericInput.Held

/-! After clearing the INPUT flag, reset the column and normalize the entire reply. A rejected field branches directly to the retry handler. -/

namespace GWBasic.Proofs.Text.NumericInput

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineState XReg)
open ImageIndex (opcode codeSize)
open Entry.Flow.Input (Intact Keeps Filtering normalized normalLine noSpaces)
open Answer (Resumed Parked)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t v : CPU.State}
  {m u y : MachineState} {pc dst : Int64} {gas n i j reserve : Nat}
  {line bs : List UInt8}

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

end GWBasic.Proofs.Text.NumericInput
