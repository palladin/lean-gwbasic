import GWBasic.Proofs.Text.NumericInput.Row
import GWBasic.Proofs.Text.NumericInput.Receive

/-! Both passes load the same target address at 896 and the answer at 63240. The second pass starts only after successful validation. -/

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

open Entry (read_put)
verify_text L.inputPass .. L.inputPass_28

theorem beginPass (h : Active w env shadow req.resume.line req.resume.following textpc%L.inputPass s m)
    (src : SourceAt w shadow r s req.resume.line req.resume.following last)
    (targets : Targets r last req xs s) (data : Data ys s) :
    ∃ t, Path 8 textpc%L.inputPass s textpc%L.inputField t ∧
      Frame s t [.X0,.X3,.X4,.X27] ∧ PairAt last (63240+size ys) xs ys t := by
  obtain ⟨_,site,_⟩ := Control.Stack.siteOf src
  obtain ⟨lo,hi,bytes⟩ := Control.Stack.buffer h.toLive site targets.input.suffix
  have prog : Buffer last xs s := ⟨by omega,by unfold size;omega,bytes⟩
  let a := positionOf last xs
  have fit : a < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) prog.fits
  have join : CPU.widen a.toUInt8 + (CPU.widen (a/256).toUInt8 <<< 8) = .ofNat 64 a := by
    simpa only [Nat.shiftRight_eq_div_pow] using (Entry.Store.header (n := a) (by omega))
  obtain ⟨low,tail⟩ := bytesAt.cons.mp targets.pointer
  have high := (bytesAt.cons.mp tail).1
  change s.read 896 = a.toUInt8 at low
  change s.read 897 = (a/256).toUInt8 at high
  have path := steps% L.inputPass .. L.inputPass_28 from s
  simp only [get_put,ite_true,reduceCtorEq,ite_false,read_put,
    show mask 896 = 896 from rfl,show mask 897 = 897 from rfl,low,high,join] at path
  have buf : Buffer (63240+size ys) ys s :=
    ⟨by have := data.bound;omega,by omega,by rw [positionOf,Nat.add_sub_cancel];exact data.bytes⟩
  let t := (((((((s.put .X0 896).put .X27 896).put .X3 (CPU.widen a.toUInt8)).put .X0 897).put
    .X27 897).put .X0 (CPU.widen (a/256).toUInt8)).put .X3 (.ofNat 64 a)).put .X4 63240
  have fr : Frame s t [.X0,.X3,.X4,.X27] := by unfold t;keep_registers
  refine ⟨t,path,fr,prog.same fr.mem,?_,buf.same fr.mem,?_,by omega,data.source⟩
  · simp [t,get_put,a]
  · simp [t,get_put,positionOf]

theorem beginWrite (mode : s.get .X6 = 63995) :
    ∃ t, Path 5 textpc%L.lastField_8 s textpc%L.inputPass t ∧
      Frame s t [.X0,.X6] ∧ t.get .X6 = 63996 := by
  have test := steps% L.lastField_8 .. L.lastField_16 from s
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,mode] at test
  rw [ite_eq_right (by decide)] at test
  have path := extendStep (extendStep test (textstep%L.lastField_20 _)) (textstep%L.lastField_24 _)
  refine ⟨_,path,?_,?_⟩
  · keep_registers
  simp [get_put,get_compared]

end GWBasic.Proofs.Text.NumericInput
