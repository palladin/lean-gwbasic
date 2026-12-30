import GWBasic.Proofs.Text.Loop.Default

/-! The stack limit is checked after converting the limit and before reading STEP. The bound goes into the reserved frame. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Tokens)
open Entry (Frame get_put compared compared_eq located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow.Loop (At span narrowBytes)
open Entry.Flow.Stack (base)
open Entry.Flow.Assignment (name)
open Entry.Packed (Holds width)
open Entry.Scan.Extended.Conversion (startSite limitSite stepSite)
open Statement (Fragment delimiter)
open Expression (Input args rest budget Caller)
open Expression.Temps (skipCost)
open Evaluation (Focus)
open Spec (Code Token spaces Value NumericType Datum Variable)
open Spec.Session (lift perform invalidCounter)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env e : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n depth : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys raw : Code} {i : Fin 26} {kind : NumericType}
  {P : Invariant} {pending : Spec.Pending} {start bound stride v : Value}


theorem saveLimit (h : Focus w env shadow r loc lines stop n xs textpc%L.saveLimit s m)
    (narrow : kind ≠ .double) (first : At s 880 start) (x : start.kind = kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s bound) (y : bound.kind = kind)
    (pending : Spec.Pending) (enough : budget {} xs+4088000 ≤ gas) :
    Matches (Related P) (afterLimit w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length start (args xs)
      env (env.state w pending) bound) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 8
  obtain ⟨g,a,b,left,fr,ha,ptr,upper,run⟩ := Control.Stack.available h.active
    (dst:=textpc%L.saveLimit_4) (textstep%L.saveLimit _) j
  rw [run]
  by_cases space : env.stack.length < Spec.frameLimit
  case neg =>
    rw [ite_eq_left (Nat.le_of_not_gt space)] at ha
    unfold afterLimit
    rw [ite_eq_right space]
    exact ha.fail Control.Repair.correction .memory pending (by omega)
  rw [ite_eq_right (Nat.not_le.mpr space)] at ha
  have fit := Entry.Flow.Loop.room space
  have small := narrowBytes narrow
  have pos : a.get .X8+8 = .ofNat 64 (base env.stack.length+8) := by
    rw [ptr space,BitVec.ofNat_add];rfl
  obtain ⟨k,rfl⟩ := splitGas g 82
  obtain ⟨l,t,u,low,wr,last,high,eq⟩ := writeAt ha (val.frame fr) pos
    (.inl ⟨by omega,by rw [y];omega⟩) (dst:=textpc%L.saveLimit_12)
    (textstep%L.saveLimit_4 _) (textstep%L.saveLimit_8 _) k
  have size := Entry.Packed.size_le start.kind
  obtain ⟨site,cur⟩ := lowWrite (env:=env) ha.toLive (h.source.keep fr) h.input.suffix (Control.Reference.keep h.cursor fr)
    wr (by rw [span,y];omega)
  have ready : Focus w env shadow r loc lines stop n xs textpc%L.saveLimit_12 t u :=
    ⟨h.ok,h.input,site,last,cur,(h.machine.area.upper (upper.trans high)).count,h.capacity⟩
  have saved : Limits t env.stack.length kind start bound :=
    ⟨narrow,space,wr.preserve (by rw [span,y];omega) (first.same fr.mem) (by rw [span];omega)
      (.inr (by rw [span,y];omega)),wr.bytes (by rw [span,y];omega),x,y⟩
  rw [eq]
  exact selectStep ready saved ((wr.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans dest)) pending (by omega)

end GWBasic.Proofs.Text.Loop
