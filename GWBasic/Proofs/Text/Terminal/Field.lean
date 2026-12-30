import GWBasic.Proofs.Text.Terminal.Initial

/-! A computed byte replaces its own sentinel and leaves both adjacent arguments and the saved command intact. -/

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

theorem record (h : Focus w env shadow r loc lines last n xs textpc%L.screenField_48 s m)
    (buf : Slots m.data key vs) (fit : vs.length < 3)
    (ptr : s.get .X2 = .ofNat 64 (slot vs.length))
    (value : s.get .X17 = .ofNat 64 i) (limit : i ≤ 255) (gas : Nat) :
    ∃ u, Focus w env shadow r loc lines last n xs textpc%L.screenField_52 s u ∧
      Slots u.data key (vs++[some i]) ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data := h.active.here.rep.state.data.pc s.pc
  have patch := changed vs.length i fit
  have step := indexed h.active.here.base ((congrFun data.values .X2).trans ptr)
    ((congrFun data.values .X17).trans value) limit (mapped h.active.saved.persistent patch.low patch.high)
  obtain ⟨after,run⟩ := write h.active patch step gas
  exact ⟨_,⟨h.ok,h.input,h.source,after,h.cursor,
    (patch.same _ _ _ (by decide) (by decide)).trans h.counter,h.capacity⟩,
    buf.append fit limit,run⟩

theorem fetch (h : Active w env shadow loc lines pc s m) (buf : Slots m.data key vs)
    (reg : XReg) (i gas : Nat) (lt : i < 3 := by decide)
    (op : opcode pc = ⟨.W32,.LDRH reg (atOffset (slot i))⟩ := by rfl)
    (ok : AArch64.ordinary reg := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel)
    (scratch : reg ∉ [XReg.X9,.X11,.X24,.X12,.X10,.X13] := by decide) :
    ∃ b, Active w env shadow loc lines (pc+4) (s.put reg (.ofNat 64 (code (field vs i)))) b ∧
      Slots b.data key vs ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have step := load (pc:=pc) (off:=slot i) h.here.base (by unfold slot;omega) reg (buf.small i).le (buf.read i lt)
  rw [←op] at step
  obtain ⟨b,next,kept,run⟩ := h.assigned step gas ok bound valid (by rw [op];exact nofun) scratch
  exact ⟨b,next,buf.keep (.upper kept),run⟩

def target : Setting → Int64
  | .screen => textpc%L.screenReady_40
  | .color => textpc%L.colorCommand
  | .width => textpc%L.widthCommand
  | .locate => textpc%L.locateCommand

structure Loaded (s : CPU.State) (vs : Args) : Prop where
  small : ∀ i, Small (field vs i)
  first : s.get .X3 = .ofNat 64 (code (field vs 0))
  second : s.get .X5 = .ofNat 64 (code (field vs 1))
  third : s.get .X7 = .ofNat 64 (code (field vs 2))

end GWBasic.Proofs.Text.Terminal
