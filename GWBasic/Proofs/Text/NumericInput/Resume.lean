import GWBasic.Proofs.Text.NumericInput.Write
import GWBasic.Proofs.Text.Frames.Token

/-! After the last assignment the machine copies the program cursor back to X4. It rereads the delimiter and resumes the suspended statement. -/

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Screen (Aligned)
variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value}
open Core
open Entry (Frame get_put get_compared compared compared_eq compared_ge located leading splitGas)
open Entry.Flow.Input (passId passKeep signed atomRegs fieldRegs Field Malformed noneBad)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more nextRegs)
open Kraken.AArch64 (XReg)
variable {s t u : CPU.State} {b : UInt8} {gas last n k : Nat} {pc dst next : Int64}
  {neg : Bool} {rs : List XReg} {field : Field}
open Statement (Fragment Rest)
open Expression (Input args rest PointerAt)
open Entry.Flow.Assignment (name)
open Entry.Flow renaming address → positionOf
open Spec (NumericType Request Variable)
variable {r : Fragment} {i : Fin 26} {kind : NumericType} {tail ds : Code}
  {names : List Variable} {req : Request} {stop : Nat}
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {m u' : Kraken.AArch64.MachineState} {reg : XReg}
open Entry.Flow.Input (pairRegs)
open Entry.Flow.Input (lastSpec moreSpec missing)
open Control (Active Live SourceAt)
open Entry.Store.Extended (CodeOK)
open Spec.Session (lift)
variable {P : Invariant} {pairs : List (Variable × Value)}
open Entry.Packed (width)
open Entry.Scan.Extended.Conversion (inputSite deliveryRegs callRegs)
open Assignment (bank)
variable {input : Value} {budget : Nat}

private theorem resumePath (buf : Buffer last xs s) (addr : s.get .X3 = .ofNat 64 (positionOf last xs)) :
    ∃ t, Path 6 textpc%L.inputDone s textpc%L.afterStatement t ∧
      Frame s t nextRegs ∧ Cursor last (packed xs) t := by
  let a := (s.put .X4 (s.get .X3)).put .X30 textpc%L.inputDone_8
  have fa : Frame s a [.X4,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have ptr : a.get .X4 = .ofNat 64 (positionOf last xs) := by simp [a,get_put,addr]
  have src := (buf.same fa.mem).ptr ptr
  obtain ⟨t,run,ft,cur⟩ := Control.Stack.token src.fits src.size src.data src.ptr
  rw [show CPU.returnPC a .X30 = textpc%L.inputDone_8 by simp [CPU.returnPC,a,get_put];rfl] at run
  have read : Path 3 textpc%L.readToken a textpc%L.inputDone_8 t := ⟨3,by decide,run⟩
  have path := (steps% L.inputDone .. L.inputDone_4 from s).add read
  exact ⟨t,extendStep path (textstep%L.inputDone_8 t),
    (fa.weaken (by decide)).trans (ft.weaken (by decide)),cur⟩

private theorem toDone (mode : s.get .X6 = 63996) :
    ∃ t, Path 3 textpc%L.lastField_8 s textpc%L.inputDone t ∧ Frame s t [.X0] := by
  have path := steps% L.lastField_8 .. L.lastField_16 from s
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    mode,beq_self_eq_true] at path
  exact ⟨_,path,(Frame.refl.put (by decide)).cmp⟩

theorem complete (ok : CodeOK r.encoded.body) (edge : Rest r xs req.resume.body)
    (h : Normalized ys) (endAt : unpack ys = []) (base : 1400015 ≤ budget) :
    Continue P env r req last stop budget xs ys [] := by
  intro w shadow s m gas src a buf addr cur mode enough
  obtain ⟨b,step,fb⟩ := lastField buf addr h cur edge
  rw [ite_eq_left endAt] at step
  obtain ⟨c,path,fc⟩ := toDone ((fb.reg _ (by decide)).trans mode)
  have fr := fb.trans (fc.weaken (by decide))
  obtain ⟨t,run,ft,ptr⟩ := resumePath (buf.same fr.mem) ((fr.reg _ (by decide)).trans addr)
  have all : Frame s t pairRegs := (fr.weaken (by decide)).trans (ft.weaken (by decide))
  obtain ⟨k,le,exec⟩ := (step.add path).add run
  obtain ⟨j,rfl⟩ := splitGas gas (0+k)
  obtain ⟨u,last,eq⟩ := Control.Path.reach a all (exec 0) j
  rw [eq,Spec.receive.commit]
  exact (src.keep all).resume ok edge last ptr (.answer req) (by omega)

end GWBasic.Proofs.Text.NumericInput
