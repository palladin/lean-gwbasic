import GWBasic.Proofs.Text.Terminal.Background

/-! Bit 3 selects the bright ANSI range. The foreground escapes are issued before checking the background index. -/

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
open Interactive.Entry.Test (Case Checks)
open Evaluation (Focus)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Rest delimiter)
open Interactive.Entry (encoded encoded_append output_match)
variable {rs : List XReg} {newEnv : Runtime}
open Interactive.Entry.Extended.Diagnostic (Message region exec more)
open Interactive.Entry.Display.Extended (unsignedRegs)
open Interactive.Entry.Flow (output_append)
open Spec.Text (colorCode)
variable {fg bg : Option Nat} {base : Nat}


private theorem intensity (h : Ending w env shadow r loc lines last xs textpc%L.foreground s m)
    (small : i < 32) (value : s.get .X3 = .ofNat 64 i) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X16] ∧ Ending w env shadow r loc lines last xs textpc%L.paint t u ∧
      t.get .X16 = .ofNat 64 (colorBase i) ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let a := s.put .X16 30
  let b := CPU.tested a .X3 8
  have cmp : b.equal = true ↔ i % 16 < 8 := by
    change (a.get .X3 &&& 8 == 0) = true ↔ _
    rw [show a.get .X3 = .ofNat 64 i by simp [a,get_put,value],(paletteValue small).2.2,decide_eq_true_eq]
  have fr : Frame s a [.X16] := Frame.refl.put (by decide)
  obtain ⟨x,first,sa⟩ := h.step fr (textstep%L.foreground _) (gas+3)
  obtain ⟨y,second,sb⟩ := first.step (rs:=[]) Frame.refl.test (textstep%L.foreground_4 _) (gas+2)
  obtain ⟨z,third,sc⟩ := second.step (rs:=[]) .refl (textstep%L.foreground_8 b) (gas+1)
  rw [sa,sb,sc]
  by_cases low : i % 16 < 8
  · rw [ite_eq_left (cmp.mpr low)] at third
    refine ⟨gas+1,b,z,by omega,fr.test,third,?_,rfl⟩
    change a.get .X16 = _
    simp [a,get_put,colorBase,low]
  · rw [ite_eq_right (mt cmp.mp low)] at third
    obtain ⟨u,last,sd⟩ := third.step (rs:=[.X16]) (Frame.refl.put (by decide)) (textstep%L.foreground_12 _) gas
    exact ⟨gas,_,u,Nat.le_refl _,fr.test.put (by decide),last,by simp [get_put,colorBase,low],sd⟩

theorem foreground (h : Ending w env shadow r loc lines last xs textpc%L.foreground s m)
    (small : i < 32) (value : s.get .X3 = .ofNat 64 i)
    (limit : Small bg) (back : s.get .X5 = .ofNat 64 (code bg))
    (enough : 1400195 ≤ gas) :
    Matches (Related P) (output (encoded (paintText (colorBase i) i))
      (backgroundResult w env pending loc lines xs bg)) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 4
  obtain ⟨j,t,u,le,fr,start,base,eq⟩ := intensity h small value g
  obtain ⟨k,rfl⟩ := splitGas j 89
  obtain ⟨q,v,b,lo,f,done,run⟩ := paint start (dst:=textpc%L.background) small
    ((fr.reg _ (by decide)).trans value) base (by unfold colorBase;split <;> decide) (textstep%L.paint _) k
  rw [eq,run]
  exact output_match _ (background done limit
    ((f.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans back)) (by omega))

end GWBasic.Proofs.Text.Terminal
