import GWBasic.Proofs.Text.NumericInput.PassStart

/-! Reduce an arbitrary INPUT reply to a retry or the conversion and assignment of a validated list of pairs. -/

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
