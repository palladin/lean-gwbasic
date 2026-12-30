import GWBasic.Proofs.Text.Terminal.Slots

/-! At command entry the tag is saved and all three argument slots are reset to 256. -/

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

open High (storeBytes)
open Evaluation (Focus)
open Expression (Caller)
variable {off : Nat}
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)

verify_text L.screenCommand_4 .. L.screenCommand_4
verify_text L.screenCommand_20 .. L.screenField_44
verify_text L.screenField_52 .. L.screenEmpty_4
verify_text L.screenEmpty_12 .. L.screenApply_24
verify_text L.screenApply_32 .. L.screenApply_40
verify_text L.screenReady_16 .. L.widthCommand_12
verify_text L.widthValid_4 .. L.widthValid_8

def emptySlots (d : MachineData) := put (put (put d 0 256) 1 256) 2 256

theorem reset (tag : HasWord d 65992 key.tag) : Slots (emptySlots d) key [] := by
  refine ⟨tagKept (by decide) _ (tagKept (by decide) _ (tagKept (by decide) _ tag)),?_,?_⟩
  · intro i j
    simp [field]
  intro i lt
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases' with rfl|rfl|rfl
  · exact other _ (by decide) (by decide) (by decide) _
      (other _ (by decide) (by decide) (by decide) _ (stored d 0 none))
  · exact other _ (by decide) (by decide) (by decide) _ (stored _ 1 none)
  · exact stored _ 2 none

theorem sentinel (h : Active w env shadow loc lines pc s m) (value : s.get .X0 = 256)
    (i gas : Nat) (lt : i < 3 := by decide)
    (ins : opcode pc = ⟨.W32,.STRH XReg.X0 (atOffset (slot i))⟩ := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    let u : MachineState := ⟨put m.data i 256,pc+4⟩
    Active w env shadow loc lines (pc+4) s u ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data := h.here.rep.state.data.pc s.pc
  have buf := changed i 256 lt
  have step := rawHalf (pc:=pc) (off:=slot i) (i:=256) h.here.base (by unfold slot;omega)
    ((congrFun data.values .X0).trans value) (by decide) (mapped h.saved.persistent buf.low buf.high)
  rw [←ins] at step
  exact write h buf step gas bound valid (by rw [ins];exact nofun)

theorem initial (h : Active w env shadow loc lines textpc%L.screenCommand s m)
    (tag : s.get .X1 = .ofNat 64 key.tag) (scratch : Count m.data 0) (gas : Nat) :
    ∃ t u, Frame s t [.X0] ∧ Active w env shadow loc lines textpc%L.screenCommand_20 t u ∧
      Count u.data 0 ∧ Slots u.data key [] ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨start,a⟩ := saveWord h .X1 456 tag (gas+4)
  have fr : Frame s (s.put .X0 256) [.X0] := Frame.refl.put (by decide)
  obtain ⟨t,next,high,b⟩ := start.advance fr (textstep%L.screenCommand_4 _) (gas+3)
  have value : (s.put .X0 256).get .X0 = 256 := by simp [get_put]
  obtain ⟨first,c⟩ := sentinel next value 0 (gas+2)
  obtain ⟨second,d⟩ := sentinel first value 1 (gas+1)
  obtain ⟨third,e⟩ := sentinel second value 2 gas
  have kept : HasWord t.data 65992 key.tag :=
    (high.memory _ _ (by decide) (by decide)).trans (High.read _ _ _)
  have zero : Count t.data 0 :=
    (high.memory _ _ (by decide) (by decide)).trans
      ((High.other _ _ _ (by decide) (by decide) (by decide)).trans scratch)
  refine ⟨_,_,fr,third,?_,reset kept,a.trans (b.trans (c.trans (d.trans e)))⟩
  exact ((changed 2 256 (by decide)).same _ _ _ (by decide) (by decide)).trans
    (((changed 1 256 (by decide)).same _ _ _ (by decide) (by decide)).trans
      (((changed 0 256 (by decide)).same _ _ _ (by decide) (by decide)).trans zero))

end GWBasic.Proofs.Text.Terminal
