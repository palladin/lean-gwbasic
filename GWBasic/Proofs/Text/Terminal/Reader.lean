import GWBasic.Proofs.Text.Terminal.Arguments
import GWBasic.Proofs.Text.Evaluation.Check

/-! Between fields, X2 points at the current slot. The command tag and the three halfwords survive all delimiter tests. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)
open Control.Path (exec more reach)
open Interactive.Entry.Test (Case Checks)
open Evaluation (Focus)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Rest delimiter)
open Interactive.Entry (encoded encoded_append output_match)
variable {rs : List XReg} {newEnv : Runtime}
open Spec.Text (colorCode)
open Evaluation (resume)
variable {raw tail : Code} {k : Action.Done Args} {steps : List Nat}
open Expression.Temps (At Kept skipCost)
variable {cs : List Case} {idx : Nat}


structure Reader (w : Spec.Workspace) (env : Runtime) (shadow : Spec.Workspace)
    (r : Fragment) (loc : Option Nat) (lines : List Spec.Line) (last n : Nat)
    (xs : Code) (key : Setting) (vs : Args) (idx : Nat)
    (pc : Int64) (s : CPU.State) (m : MachineState) : Prop where
  focus : Focus w env shadow r loc lines last n xs pc s m
  buf : Slots m.data key vs
  ptr : s.get .X2 = .ofNat 64 (slot idx)

namespace Reader

theorem keep (h : Reader w env shadow r loc lines last n xs key vs idx pc s m)
    (fr : Frame s t []) (next : At n dst t u) (high : CPU.PreservesUpper m.data u.data) :
    Reader w env shadow r loc lines last n xs key vs idx dst t u :=
  ⟨h.focus.move fr next high,h.buf.keep (.upper high),(fr.reg _ (by decide)).trans h.ptr⟩

theorem test (h : Reader w env shadow r loc lines last n xs key vs idx pc s m)
    (checks : Checks exec reg dst pc cs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧
      Reader w env shadow r loc lines last n xs key vs idx (Interactive.Entry.Test.select dst (s.get reg) cs) t u ∧
      Console.cycle .terminal (gas+cs.length*2) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨t,fr,path⟩ := Expression.Path.test checks s
  obtain ⟨g,u,le,next,high,eq⟩ := h.focus.machine.walk path gas
  exact ⟨g,t,u,le,h.keep fr next high,eq⟩

theorem inspect (h : Reader w env shadow r loc lines last n xs key vs idx pc s m)
    (name : String) (yes : Int64) (checks : Checks exec .X1 dst (pc+4) cs)
    (gas : Nat) (ins : opcode pc = Control.ZeroBranch.instruction false .X1 name := by rfl)
    (lab : (name,yes) ∈ ImageIndex.labels := by decide +kernel)
    (bound : index pc < codeSize := by decide +kernel)
    (hit : addressOK codeSize yes := by decide +kernel)
    (miss : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ Reader w env shadow r loc lines last n xs key vs idx
      (if CPU.widen (head xs) == 0 then yes else Interactive.Entry.Test.select dst (CPU.widen (head xs)) cs) t u ∧
      Console.cycle .terminal (gas+cs.length*2+1) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,ha,ka,ea⟩ := h.focus.machine.branch false .X1 name yes (gas+cs.length*2) ins lab bound hit miss
  rw [h.focus.cursor.head,Control.ZeroBranch.take] at ha
  simp only [Bool.false_eq_true,ite_false] at ha
  rw [ea,head]
  split at ha <;> rename_i zero
  · rw [ite_eq_left zero]
    exact ⟨_,s,a,by omega,h.keep .refl ha ka,rfl⟩
  rw [ite_eq_right zero,←h.focus.cursor.head]
  exact (h.keep .refl ha ka).test checks gas

end Reader

def before : List Case :=
  [⟨.eq,58,textpc%L.screenEmpty⟩,⟨.eq,39,textpc%L.screenEmpty⟩,⟨.eq,44,textpc%L.screenNext⟩]

def following : List Case :=
  [⟨.eq,58,textpc%L.screenReady⟩,⟨.eq,39,textpc%L.screenReady⟩]

theorem beforeChecks : Checks exec .X1 textpc%L.screenField_40 textpc%L.screenField_16 before := by
  text_chain L.screenField_16 to L.screenField_40

theorem followingChecks : Checks exec .X1 textpc%L.screenApply_20 textpc%L.screenApply_4 following := by
  text_chain L.screenApply_4 to L.screenApply_20

def beginPC (b : UInt8) : Int64 :=
  if delimiter b then textpc%L.screenEmpty else
  if b = 44 then textpc%L.screenNext else textpc%L.screenField_40

def endPC (b : UInt8) : Int64 :=
  if delimiter b then textpc%L.screenReady else textpc%L.screenApply_20

theorem beginPC_eq : ∀ b : UInt8, (if CPU.widen b == 0 then (textpc%L.screenEmpty : Int64)
    else Interactive.Entry.Test.select textpc%L.screenField_40 (CPU.widen b) before) = beginPC b := by decide +kernel

theorem endPC_eq : ∀ b : UInt8, (if CPU.widen b == 0 then (textpc%L.screenReady : Int64)
    else Interactive.Entry.Test.select textpc%L.screenApply_20 (CPU.widen b) following) = endPC b := by decide +kernel

end GWBasic.Proofs.Text.Terminal
