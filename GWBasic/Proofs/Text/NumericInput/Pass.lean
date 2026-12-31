import GWBasic.Proofs.Text.NumericInput.Row
import GWBasic.Proofs.Text.NumericInput.Receive

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Entry.Flow (size)
open Spec (Code Value Request Variable)
open Record (unpack)
open Core
open Entry (Frame get_put get_compared compared_eq splitGas)
open Control.Reference (keep)
open Expression (Path extendStep Input)
open Kraken.AArch64 (XReg)
open Statement (Fragment)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Input (pairRegs)
open Control (Active SourceAt)
open Entry.Store.Extended (CodeOK)
open Spec.Session (lift)

variable {xs ys zs : Code} {c : Char} {v : Value} {s t u : CPU.State} {b : UInt8}
  {gas last n k : Nat} {pc next : Int64} {r : Fragment} {i : Fin 26} {tail : Code}
  {names : List Variable} {req : Request} {stop : Nat} {w shadow : Spec.Workspace} {env : Runtime}
  {m : Kraken.AArch64.MachineState} {reg : XReg} {P : Invariant} {pairs : List (Variable × Value)}

/-! Both passes load the same target address at 896 and the answer at 63240. The second pass starts only after successful validation. -/

section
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

end

/-! Reduce an arbitrary INPUT reply to a retry or the conversion and assignment of a validated list of pairs. -/

def Commit (P : Invariant) : Prop :=
  ∀ {w env shadow r req last stop xs ys names s m gas pairs},
    PairAt last stop xs ys s → Names r xs req.resume.body names →
    CodeOK r.encoded.body → SourceAt w shadow r s req.resume.line req.resume.following last →
    Active w (Runtime.reset env) shadow req.resume.line req.resume.following textpc%L.inputField s m →
    s.get .X6 = 63996 → Spec.fields names (unpack ys) = some pairs →
    5000000 + 3000*size xs + cost ys ≤ gas →
    Matches (Related P) (lift env (Spec.receive.commit .terminal req (state env w req) pairs))
      (Console.cycle .terminal gas (.running none m))

theorem pass (enter : Enter P) (commit : Commit P) : Pass P := by
  intro w env shadow r req last xs ys zs s m gas saved data src active mode enough
  obtain ⟨a,step,fa,atPair⟩ := beginPass active src saved.targets data
  have names := saved.targets.start
  obtain ⟨b,run,fb⟩ := validateRow atPair names ((fa.reg _ (by decide)).trans mode)
  have f : Frame s b pairRegs := (fa.weaken (by decide)).trans fb
  have hi : size ys ≤ 1275 := Nat.le_trans
    (Entry.Flow.size_le (saved.targets.input.suffix.trans r.suffix)) (Statement.code_bound r.origin)
  have bound : cost zs ≤ 40800 := by have := data.bound;unfold cost;omega
  obtain ⟨n,le,path⟩ := step.add run
  obtain ⟨g,rfl⟩ := splitGas gas (0+n)
  obtain ⟨u,after,eq⟩ := Control.Path.reach active f (path 0) g
  rw [eq,finish]
  unfold exitPC at after
  cases valid : Spec.fields req.names (unpack zs) with
  | none =>
    rw [valid] at after
    exact redo (env:=env) enter after.toLive after.frames after.column (saved.same f.mem) (by omega)
  | some pairs =>
    rw [valid] at after
    obtain ⟨c,switch,fc,second⟩ := beginWrite ((f.reg _ (by decide)).trans mode)
    obtain ⟨i,small,go⟩ := switch
    obtain ⟨j,rfl⟩ := splitGas g (0+i)
    obtain ⟨v,start,switched⟩ := Control.Path.reach (pc:=textpc%L.lastField_8) after fc (go 0) j
    have fr : Frame s c (.X6::pairRegs) := (f.weaken (by decide)).trans (fc.weaken (by decide))
    obtain ⟨t,restart,ft,next⟩ := beginPass start (src.keep fr) (saved.targets.same fr.mem)
      ⟨data.source,data.bound,data.bytes.same fr.mem⟩
    obtain ⟨k,lim,final⟩ := restart
    obtain ⟨l,rfl⟩ := splitGas j (0+k)
    obtain ⟨y,atField,back⟩ := Control.Path.reach start ft (final 0) l
    rw [switched,back]
    exact commit (env:=env) next names saved.checkpoint.ok ((src.keep fr).keep ft) atField
      ((ft.reg _ (by decide)).trans second) valid (by omega)

end GWBasic.Proofs.Text.NumericInput
