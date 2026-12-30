import GWBasic.Proofs.Text.Expression.Slot
import GWBasic.Proofs.Text.Control.Branch
import GWBasic.Proofs.Text.Control.Messages
import GWBasic.Proofs.Text.Control.Failure
import GWBasic.Proofs.Text.Control.Run

/-! RUN evaluates a filename as an ordinary expression. This text
environment reports a bad file number for an empty name and file not
found for a nonempty one. Numeric arguments here are a type error. -/

namespace GWBasic.Proofs.Text.Control.Run

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (packed splitArgs)
open Expression (StringAt)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {s : CPU.State} {m : MachineState} {P : Invariant}
  {str : String} {i : Word} {gas last : Nat} {r : Statement.Fragment}

verify_text L.runType_4 .. L.runType_4
verify_text L.runType_16 .. L.runType_16

theorem lengthByte (short : str.length < 256) :
    Control.ZeroBranch.take false (CPU.widen str.length.toUInt8) = true ↔ str.isEmpty = true := by
  rw [Control.ZeroBranch.take,ite_eq_right (by decide),beq_iff_eq,
    ←BitVec.toNat_inj,Interactive.Entry.Reader.wide, String.isEmpty_iff, ←String.length_eq_zero_iff]
  change str.length % 256 = 0 ↔ str.length = 0
  rw [Nat.mod_eq_of_lt short]

def fileStatus (w : Spec.Workspace) (pending : Spec.Pending) (loc : Option Nat)
    (env : Runtime) (str : String) : Spec.Session.Transition :=
  if str.isEmpty then Spec.Session.sendError .terminal (env.state w pending) loc env
    (.message "Bad file number")
  else Spec.Session.lift env (Spec.report .terminal (env.state w pending) loc .file)

theorem name (live : Active w env shadow loc lines textpc%L.runType_8 s m)
    (ptr : s.get .X17 = Expression.address i) (slot : StringAt m.data i str)
    (pending : Spec.Pending) (enough : 214 ≤ gas) :
    Matches (Related P) (fileStatus w pending loc env str)
      (Console.cycle .terminal gas (.running none m)) := by
  have data : CPU.DataRep s m.data := live.here.rep.state.data.pc s.pc
  have valid : Mem.loadBytes m.data.dmem (CPU.val m.data .X17) 1 = some [str.length.toUInt8] := by
    rw [data.values,ptr]
    exact slot.length
  have load : Machine.cpu ImageIndex.code.labels ⟨m.data,textpc%L.runType_8⟩
      (ImageIndex.opcode textpc%L.runType_8) =
      .ok ⟨CPU.assign m.data .X0 (CPU.widen str.length.toUInt8),textpc%L.runType_12⟩ :=
    Block.byteLoad (pc := textpc%L.runType_8) .X0 .X17 valid
  obtain ⟨j,rfl⟩ := splitGas gas 3
  obtain ⟨b,loaded,_,fst⟩ := live.assigned load (j+2)
  obtain ⟨c,check,snd⟩ := loaded.branch false .X0 "badFileNumber" textpc%L.badFileNumber (j+1)
  rw [get_put,ite_eq_left rfl] at check
  rw [fst,snd,fileStatus]
  split <;> rename_i empty
  · rw [ite_eq_left ((lengthByte slot.short).mpr empty)] at check
    exact Messages.badFileNumber.message check pending
      (by change 148 + 3*15 ≤ j+1;omega)
  · rw [ite_eq_right (mt (lengthByte slot.short).mp empty)] at check
    change Active w env shadow loc lines textpc%L.runType_16 _ c at check
    obtain ⟨u,last,_,step⟩ := check.advance (Frame.refl (rs := [])) (textstep%L.runType_16 _) j
    rw [step]
    exact last.fileError pending (by omega)

def filename (loc : Option Nat) : Expression.Success := fun e st (value,_) =>
  match value with
  | .num _ => Spec.Session.lift e (Spec.report .terminal st loc .typeMismatch)
  | .str text =>
    if text.isEmpty then Spec.Session.sendError .terminal st loc e (.message "Bad file number")
    else Spec.Session.lift e (Spec.report .terminal st loc .file)

theorem continuation (repair : Correction P) (pending : Spec.Pending) (rest : Spec.Code) :
    Expression.Continuation P w shadow r loc lines last pending rest textpc%L.runType_4
      (filename loc) := by
  intro env ys s m gas v _ _ _ a _ val enough
  cases val with
  | @str str tag slot =>
    obtain ⟨g,rfl⟩ := splitGas gas 6
    obtain ⟨t,b,_,live,ptr,copy,same⟩ := Expression.Pointer.string (dst := textpc%L.runType_8)
      a (textstep%L.runType_4 s) tag slot g
    rw [same]
    exact name live ptr copy pending (by omega)
  | @num v held =>
    obtain ⟨g,rfl⟩ := splitGas gas 3
    obtain ⟨t,b,_,_,live,_,same⟩ := Expression.Pointer.call (dst := textpc%L.runType_8)
      a (textstep%L.runType_4 s) g
    have ne : ¬(s.get .X15 == 1) = true := by
      rw [held.width_eq]
      cases v.kind <;> decide
    rw [ite_eq_right ne] at live
    rw [same]
    exact Active.fail repair .typeMismatch live pending (by omega)

theorem value (repair : Correction P) (read : Expression.Read P) : Value P := by
  intro w env shadow loc lines s m stop gas xs r ok start src active cur scratch ge _ _ _ pending
  exact read (dst := textpc%L.runType_4) pending (filename loc) ok (Expression.keyword ok start)
    src active cur scratch (textstep%L.runType s) (by decide +kernel) (by omega)
    (continuation repair pending _)

end GWBasic.Proofs.Text.Control.Run
