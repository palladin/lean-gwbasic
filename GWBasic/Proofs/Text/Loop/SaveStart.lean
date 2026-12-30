import GWBasic.Proofs.Text.Loop.ReadLimit

/-! Only a valid TO token allows the machine to save the start value and begin the second expression. -/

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


theorem expectTo (h : Focus w env shadow r loc lines stop n (.keyword .to::xs) textpc%L.saveStart_8 s m)
    (narrow : kind ≠ .double) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (val : Holds s start) (x : start.kind = kind) (pending : Spec.Pending)
    (enough : budget {} (.keyword .to::xs)+3599000 ≤ gas) :
    Matches (Related P) (afterStart w ⟨loc,rest (.keyword .to::xs),lines⟩ (name i kind) env.stack.length
      (args (.keyword .to::xs)) env (env.state w pending) start)
      (Console.cycle .terminal gas (.running none m)) := by
  have size := Entry.Packed.size_le start.kind
  obtain ⟨j,rfl⟩ := splitGas gas 82
  obtain ⟨g,a,b,left,wr,ha,upper,run⟩ := writeAt h.active val (j:=880) (addr:=880) rfl
    (.inr ⟨by decide,by omega⟩) (dst:=textpc%L.saveStart_16)
    (textstep%L.saveStart_8 _) (textstep%L.saveStart_12 _) j
  obtain ⟨site,cur⟩ := lowWrite (env:=env) h.active.toLive h.source h.input.suffix h.cursor wr (by rw [span];omega)
  have here : Focus w env shadow r loc lines stop n (.keyword .to::xs) textpc%L.saveStart_16 a b :=
    ⟨h.ok,h.input,site,ha,cur,(h.machine.area.upper upper).count,h.capacity⟩
  have used := consumedKey h.input.toTail.toTokens
  have short := used.shorter
  have bytes := used.bytes
  have cost := Evaluation.skipNext h.input.toTail
  obtain ⟨k,rfl⟩ := splitGas g (skipCost xs)
  obtain ⟨t,u,fr,last,eq⟩ := nextKey here (dst:=textpc%L.saveStart_20) (textstep%L.saveStart_16 _) k
  rw [run,eq,show args (.keyword .to :: xs) = .keyword .to :: args xs from rfl,afterStart,←used.next]
  exact readLimit last narrow ((wr.bytes (by rw [span];omega)).same fr.mem) x
    ((fr.reg _ (by decide)).trans ((wr.reg _ (by decide)).trans dest))
    (Expression.trimmed h.input.toTail.toTokens.tail).symm pending (by simp only [budget] at enough ⊢;omega)

theorem saveStart (h : Focus w env shadow r loc lines stop n xs textpc%L.saveStart s m)
    (narrow : kind ≠ .double) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (val : Holds s start) (x : start.kind = kind) (pending : Spec.Pending)
    (enough : budget {} xs+3599002 ≤ gas) :
    Matches (Related P) (afterStart w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length (args xs)
      env (env.state w pending) start) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,fr,last,eq⟩ := h.require (keywordByte .to) textpc%L.saveStart_8
    (textstep%L.saveStart _) (fun a => textstep%L.saveStart_4 a) j
  rw [eq]
  by_cases found : head xs = keywordByte .to
  · rw [ite_eq_left found] at last
    obtain ⟨ys,rfl⟩ := (Conditional.leadingKey h.input.toTail.toTokens).mp found
    exact expectTo last narrow ((fr.reg _ (by decide)).trans dest) (val.frame fr) x pending (by omega)
  rw [ite_eq_right found] at last
  rw [afterStart]
  · exact last.active.syntaxError Control.Repair.correction pending (by omega)
  exact fun ts eq => found ((keywordHead h.input.toTail.toTokens .to).mp ⟨ts,eq⟩)

end GWBasic.Proofs.Text.Loop
