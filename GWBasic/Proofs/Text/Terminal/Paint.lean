import GWBasic.Proofs.Text.Terminal.Mix

/-! Palette printing calls the shared decimal writer, appends the SGR terminator and returns through X8. -/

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


def paintText (base i : Nat) := toString (base + colorCode i) ++ "m"

theorem paint (h : Ending w env shadow r loc lines last xs pc s m)
    (small : i < 32) (index : s.get .X3 = .ofNat 64 i) (start : s.get .X16 = .ofNat 64 base)
    (limit : base ≤ 90)
    (call : Block.atInstruction pc s = .ok (.internal,located textpc%L.palette
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (ok : addressOK codeSize dst := by decide +kernel) :
    ∃ g t b, gas ≤ g ∧ Frame s t paintRegs ∧ Ending w env shadow r loc lines last xs dst t b ∧
      Console.cycle .terminal (gas+89) (.running none m) =
        output (encoded (paintText base i)) (Console.cycle .terminal g (.running none b)) := by
  let v := s.put .X30 dst.toUInt64.toBitVec
  have fr : Frame s v [.X30] := Frame.refl.put (by decide)
  obtain ⟨a,ha,sa⟩ := h.step fr call (gas+88) plain
  obtain ⟨b,t,f,hb,link,value,sb⟩ := mix ha small ((fr.reg _ (by decide)).trans index)
    ((fr.reg _ (by decide)).trans start) (gas+81)
  have size := (paletteValue small).2.1
  obtain ⟨g,c,u,le,k,hc,sc⟩ := hb.number (dst:=textpc%L.palette_32)
    (by omega) value (textstep%L.palette_28 _) (gas+4)
  obtain ⟨q,rfl⟩ := splitGas g 4
  obtain ⟨d,y,written,hd,sd⟩ := hc.literal paletteEnd (q+1)
  have back : CPU.returnPC d .X8 = dst := by
    rw [CPU.returnPC,written.reg _ (by decide),k.reg _ (by decide)]
    change CPU.returnPC b .X8 = _
    rw [link]
    simp [v,CPU.returnPC,get_put]
  obtain ⟨z,last,se⟩ := paletteReturn hd back q ok
  have frames : Frame s d paintRegs :=
    (((fr.weaken (by decide)).trans f).trans (k.weaken (by decide))).trans (written.weaken (by decide))
  refine ⟨q,d,z,by omega,frames,last,?_⟩
  rw [sa,sb,sc,paintText,encoded_append,output_append]
  rw [show 0 + 3 * (encoded "m").length = 3 from rfl,show q+1+3=q+4 from rfl] at sd
  rw [sd,se]

end GWBasic.Proofs.Text.Terminal
