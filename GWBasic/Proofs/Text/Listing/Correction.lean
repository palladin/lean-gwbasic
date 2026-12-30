import GWBasic.Proofs.Text.Listing.Repair
import GWBasic.Proofs.Text.Listing.Search
import GWBasic.Proofs.Text.Control.StoredGoTo
import GWBasic.Proofs.Text.Prefix

/-! A syntax error in a stored line returns to the editor with exactly
that line prefilled. The caller does not have to supply an EDIT proof. -/

namespace GWBasic.Proofs.Text.Control.Repair

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas transfer encoded map_output)
open Interactive.Entry.Extended.Diagnostic
open Interactive.Entry.Flow (output_append)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Spec.Environment} {n gas : Nat}
  {s t : CPU.State} {m u : MachineState} {P : Invariant}


variable {pre post : List Row} {r : Row}

private theorem next {pc dst rs sp sp'} (live : Live w env shadow pc s m sp)
    (fr : Frame s t rs) (here : Reader.Result s m dst t u sp')
    (curr : XReg.X9 ∉ rs := by decide) (last : XReg.X11 ∉ rs := by decide) :
    Live w env shadow dst t u sp' := by
  have limit := (fr.reg _ last).trans live.limit
  exact ⟨live.saved.unchanged here.memory,
    transfer live.stored fr.mem (fr.reg _ curr) (by rw [←program_size];exact limit),limit,
    ⟨here.rep,here.base,here.stack,here.slot,⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩⟩

theorem correctPrompt {sp} (live : Live w env shadow textpc%L.ok s m sp)
    (mode : s.get .X24 = 2) (value : s.get .X12 = .ofNat 64 r.number)
    (column : s.get .X13 = 0) (p : Position w shadow pre (r::post)) (budget : 1153368 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env (Spec.emit "Ok\r\n" (Spec.prefill w r.source)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 25
  obtain ⟨a,restored,step⟩ := Reader.restore_stack live.here (gas := k+23)
  let v := s.put .X0 262144
  have start : Frame s v [.X0] := Frame.refl.put (by decide)
  have last := next live start restored
  obtain ⟨t,fr,zero,num,path⟩ := redirect (s := v) (by simp [v,get_put,mode])
    (by simp [v,get_put,column]) ((start.reg _ (by decide)).trans value)
  obtain ⟨b,rep,kept,_,same⟩ := Block.append (region := region) (g := 23)
    (dst := located textpc%L.editLine t) (bs := [79,107,13,10]) last.here.rep path k
  have here := last.move fr rep kept
  have target := p.target live.saved.table
  have result := Listing.edit (P := P) here num (live.recordAt p).small (Nat.zero_le _) zero (gas := k)
    (by omega) (Spec.Session.lift env (Spec.prefill w r.source))
    (by intro h; cases target.symm.trans h)
  rw [target] at result
  rw [step,same,Spec.Session.lift,Spec.emit,map_output]
  exact Interactive.Entry.output_match _ result

private theorem report {l : Spec.Line} {rest : List Spec.Line}
    (st : Spec.State) (target : st.work.target l.number = some (l :: rest)) :
    Spec.report .terminal st (some l.number) .syntaxError =
      output (Entry.Display.margin st.column ++ message l.number) (Spec.emit "Ok\r\n" (Spec.prefill st.work l)) := by
  have found : (do
      guard (Spec.Diagnostic.syntaxError == Spec.Diagnostic.syntaxError)
      let n ← some l.number
      (← st.work.target n).head?) = some l := by
    change (st.work.target l.number).bind List.head? = _
    rw [target]; rfl
  unfold Spec.report
  simp only [found,Option.elim_some,Spec.notice]
  rw [Entry.Display.start_spec,output_append]
  apply congrArg (output (Entry.Display.margin st.column))
  change output (encoded ("Syntax error" ++ (" in " ++ toString l.number) ++ "\r\n")) _ = _
  rw [Interactive.Entry.encoded_append,Interactive.Entry.encoded_append,Interactive.Entry.encoded_append,
    List.append_assoc,List.append_assoc]
  rfl

theorem correction : Correction P := by
  intro st env shadow pre r post s m gas sp live p mode num bound column budget
  obtain ⟨k,rfl⟩ := splitGas gas 156
  obtain ⟨g,t,left,fr,zero,mark,path⟩ :=
    announceError mode num (live.recordAt p).small bound column k
  obtain ⟨b,here,shown⟩ := Reader.emit_message live.here (by decide +kernel) path
  have reached := next live fr here
  have result := correctPrompt (P := P) reached mark ((fr.reg _ (by decide)).trans num)
    zero p (gas := g) (by omega)
  have msg := report (l := r.source) st (p.target live.saved.table)
  change Spec.report .terminal st (some r.number) .syntaxError =
    output (Entry.Display.margin st.column ++ message r.number) (Spec.emit "Ok\r\n" (Spec.prefill st.work r.source)) at msg
  rw [shown,msg,Spec.Session.lift,map_output]
  exact Interactive.Entry.output_match _ result

end GWBasic.Proofs.Text.Control.Repair
