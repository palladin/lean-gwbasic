import GWBasic.Proofs.Interactive.Input.Restore

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64

variable {s : Spec.State} {req : Spec.Request} {m : CPU.State} {gas budget : Nat}

verify_pc L.redoInput_144 .. L.redoInput_152
verify_pc L.answerReady_12 .. L.answerReady_20

def retry (s : Spec.State) (req : Spec.Request) :=
  Spec.emit "?Redo from start\r\n" (Spec.ask s req)

private theorem notice : Message pc%L.redoInput pc%L.redoInput_144
    "?Redo from start\r\n".toUTF8.data.toList := by
  exact Message.append (b := pc%L.redoInput_64)
    (xs := "?Redo fr".toUTF8.data.toList) (ys := "om start\r\n".toUTF8.data.toList)
    (by emit_bytes) (Message.append (b := pc%L.redoInput_128)
      (xs := "om start".toUTF8.data.toList) (ys := "\r\n".toUTF8.data.toList)
      (by emit_bytes) (by emit_bytes))

/-- After malformed input the original INPUT statement emits exactly
the same prompt, including a possible custom prompt and separator. -/
theorem redo (fixLine : Correction) (h : Suspension s req m) (lo : 1256100 ≤ gas) :
    Sim (retry s req) (exec gas pc%L.redoInput m) := by
  obtain ⟨j,rfl⟩ := splitGas gas 54
  obtain ⟨a,fr,out⟩ := notice.frame m j
  change exec (j+54) _ _ = _ at out
  obtain ⟨k,rfl⟩ := splitGas j 2
  obtain ⟨g,t,left,run,_,stop,cs,ds,act,place,cur,src,ok,_⟩ :=
    restore (h.keep fr) pc%L.redoInput_152 (by omega : 1256001+29 ≤ k)
  obtain ⟨l,rfl⟩ := splitGas g 1
  let p := {req.resume with body := .keyword .input :: cs}
  have status : Status s p stop t := ⟨act,place,src⟩
  have step := enter fixLine status cur src (by omega : 1256000 ≤ l)
  have parsedOk : parsed p cs = some req := ok
  rw [response,parsedOk] at step
  rw [out]
  apply Match.output
  execute_pc L.redoInput_144 .. L.redoInput_148
  change exec k _ ((a.put .X8 888).put .X30 pc%L.redoInput_152) = _ at run
  rw [run,more (step%L.redoInput_152 _)]
  exact step

structure Ready (s : Spec.State) (req : Spec.Request) (cs : Spec.Code) (m : CPU.State) : Prop where
  held : Suspension s req m
  answer : Answer cs m
  mode : m.get .X6 = 63995
  context : ∃ stop ys, Active s req.resume.line m ∧
    Place s.work m stop req.resume.line req.resume.following ∧ TargetsAt req stop ys m

theorem ready (h : Suspension s req m) {cs : Spec.Code} (answer : Answer cs m)
    (lo : budget+32 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.answerReady_12 m = exec g pc%L.inputPass t ∧
      Ready s req cs t := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨g,t,left,run,fr,stop,ds,zs,act,place,_,_,_,targets⟩ :=
    restore h pc%L.answerReady_20 (by omega : budget+1+29 ≤ k)
  obtain ⟨j,rfl⟩ := splitGas g 1
  let u := t.put .X6 63995
  have fu : Frame t u [.X6] := Frame.refl.put (by decide)
  refine ⟨j,u,by omega,?_,(h.keep fr).keep fu,⟨answer.src,answer.bytes.same (fu.mem.trans fr.mem)⟩,
    by simp [u,get_put],stop,zs,act.keep fu,place.keep (fu.reg _ (by decide)) rfl,
    targets.buf.keep fu.mem,targets.reach,targets.ptr.same fu.mem,targets.names,targets.rest⟩
  execute_pc L.answerReady_12 .. L.answerReady_16
  change exec k _ ((m.put .X8 888).put .X30 pc%L.answerReady_20) = _ at run
  rw [run,more (step%L.answerReady_20 _)]

end GWBasic.Proofs.Interactive.Entry.Flow.Input
