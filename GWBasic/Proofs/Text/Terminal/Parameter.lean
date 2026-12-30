import GWBasic.Proofs.Text.Terminal.Cursor

/-! Print a cursor parameter with its escape prefix, preserving both the remaining arguments and the statement cursor. -/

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
variable {col row vis : Option Nat}


variable {moveAt callAt : Int64}

theorem Ending.parameter (h : Ending w env shadow r loc lines last xs pc s m)
    (pre : Message pc moveAt bs) (small : i ≤ 255) (value : s.get reg = .ofNat 64 i)
    (move : ∀ t, Block.atInstruction moveAt t = .ok (.internal,located callAt (t.put .X16 (t.get reg))))
    (call : ∀ t, Block.atInstruction callAt t = .ok (.internal,located textpc%L.unsigned
      (t.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (keep : reg ∉ [XReg.X0,.X30] := by decide)
    (plain : moveAt ≠ ImageIndex.pollPC := by decide +kernel)
    (ordinary : (region.cut callAt || callAt == ImageIndex.pollPC) = false := by decide +kernel) :
    ∃ g t b, gas ≤ g ∧ Frame s t unsignedRegs ∧ Ending w env shadow r loc lines last xs dst t b ∧
      Console.cycle .terminal (gas+78+(0+3*bs.length)) (.running none m) = output bs
        (output (encoded (toString i)) (Console.cycle .terminal g (.running none b))) := by
  obtain ⟨a,u,fr,beginning,prefixOut⟩ := h.literal pre (gas+78)
  have f : Frame a (a.put .X16 (a.get reg)) unsignedRegs := Frame.refl.put (by decide)
  obtain ⟨b,next,eq⟩ := beginning.step f (move a) (gas+77) plain
  have num : (a.put .X16 (a.get reg)).get .X16 = .ofNat 64 i := by
    rw [get_put,ite_eq_left rfl,fr.reg _ keep,value]
  obtain ⟨g,t,c,le,endFrame,done,run⟩ := next.number (by omega) num (call _) gas ordinary
  refine ⟨g,t,c,le,((fr.weaken (by decide)).trans f).trans endFrame,done,?_⟩
  rw [prefixOut,eq,run]

theorem closeAt (h : Ending w env shadow r loc lines last xs pc s m)
    (buf : Coordinates s row col vis) (ok : validColumn col)
    (msg : Message pc dst bs) (jump : ∀ t, Block.atInstruction dst t =
      .ok (.internal,located textpc%L.cursorShape t))
    (enough : 1400026+3*bs.length ≤ gas) (plain : dst ≠ ImageIndex.pollPC := by decide +kernel) :
    Matches (Related P) (output bs (placed w env pending loc lines xs col vis))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas (0+3*bs.length)
  obtain ⟨t,a,fr,next,out⟩ := h.literal msg g
  obtain ⟨k,rfl⟩ := splitGas g 1
  obtain ⟨b,last,run⟩ := next.step (rs:=[]) .refl (jump _) k plain
  rw [out,run]
  exact output_match bs (shape last (buf.keep fr) ok (by omega))

end GWBasic.Proofs.Text.Terminal
