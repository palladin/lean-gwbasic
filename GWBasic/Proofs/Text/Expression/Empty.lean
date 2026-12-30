import GWBasic.Proofs.Text.Expression.Priority

/-! Enter the operator check with no pending operands and leave
the expression by returning through X28. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}

open Temps (At)
open Control.Path (exec more exactSteps)
open Interactive.Entry hiding exec more


variable {b : UInt8}

namespace Empty

verify_text L.atomReady .. L.atomReady_12
verify_text L.noPending .. L.noPending
verify_text L.popOperator .. L.popOperator_8
verify_text L.returnNumber .. L.returnNumber

private theorem initial (top : s.get .X6 = 64000) :
    ∃ t, Frame s t [.X0,.X8] ∧ t.get .X8 = 39 ∧
      Path 5 textpc%L.atomReady s textpc%L.incoming t := by
  let a := s.put .X0 64000
  let c := compared a .X6 (a.get .X0 <<< 0)
  have both : c.ge = true ∧ c.equal = true := by
    simp only [c,compared_ge,compared_eq,a,get_put,ite_true,reduceCtorEq,ite_false,top]
    decide
  have p := ((Path.step (textstep%L.atomReady s)).add
    (Path.step (textstep%L.atomReady_4 a))).add (Path.step (textstep%L.atomReady_8 c))
  rw [both.1,ite_eq_right (by decide : (!true) ≠ true)] at p
  have q := p.add (Path.step (textstep%L.atomReady_12 c))
  rw [ite_eq_left both.2] at q
  exact ⟨_,by unfold c a;keep_registers,by simp [get_put],
    q.add (Path.step (textstep%L.noPending c))⟩

private theorem leave (top : s.get .X6 = 64000) :
    ∃ t, Frame s t [.X0] ∧ Path 4 textpc%L.popOperator s (CPU.returnPC s .X28) t := by
  let a := s.put .X0 64000
  let c := compared a .X6 (a.get .X0 <<< 0)
  have eq : c.equal = true := by simp [c,compared_eq,a,get_put,top]
  have p := ((Path.step (textstep%L.popOperator s)).add
    (Path.step (textstep%L.popOperator_4 a))).add (Path.step (textstep%L.popOperator_8 c))
  rw [ite_eq_left eq] at p
  have fr : Frame s c [.X0] := (Frame.refl.put (by decide)).cmp
  have target : CPU.returnPC c .X28 = CPU.returnPC s .X28 := by
    unfold CPU.returnPC;rw [fr.reg _ (by decide)]
  rw [←target]
  exact ⟨c,fr,p.add (Path.step (textstep%L.returnNumber c))⟩

abbrev regs : List XReg := [.X0,.X5,.X8]

theorem check (top : s.get .X6 = 64000) (ch : s.get .X1 = CPU.widen b) :
    ∃ t, Frame s t regs ∧ (Incoming.priority b ≠ 39 → t.get .X5 = Incoming.priority b) ∧
      Path 37 textpc%L.atomReady s
        (if Incoming.priority b = 39 then textpc%L.popOperator else textpc%L.priority_8) t := by
  obtain ⟨a,fr,free,first⟩ := initial top
  obtain ⟨t,keep,tag,second⟩ := Incoming.decideNext ((fr.reg _ (by decide)).trans ch) free
  have eq : ∀ b : UInt8, Incoming.next b 39 =
      if Incoming.priority b = 39 then textpc%L.popOperator else textpc%L.priority_8 := by decide +kernel
  rw [eq] at second
  exact ⟨t,(fr.weaken (by decide)).trans (keep.weaken (by decide)),tag,first.add second⟩

theorem done (h : At n textpc%L.atomReady s m) (top : s.get .X6 = 64000)
    (ch : s.get .X1 = CPU.widen b) (no : Incoming.priority b = 39) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t regs ∧ At n (CPU.returnPC s .X28) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+41) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,fr,_,path⟩ := check top ch
  rw [ite_eq_left no] at path
  obtain ⟨t,keep,finish⟩ := leave ((fr.reg _ (by decide)).trans top)
  have target : CPU.returnPC a .X28 = CPU.returnPC s .X28 := by
    unfold CPU.returnPC;rw [fr.reg _ (by decide)]
  rw [target] at finish
  obtain ⟨g,u,le,last,kept,eq⟩ := h.walk (path.add finish) gas
  exact ⟨g,t,u,le,fr.trans (keep.weaken (by decide)),last,kept,eq⟩

end Empty


end GWBasic.Proofs.Text.Expression
