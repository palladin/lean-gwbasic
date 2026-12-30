import GWBasic.Proofs.Text.Terminal.Paint
import GWBasic.Proofs.Text.Terminal.Optional

/-! An omitted background leaves it unchanged. Only indices zero through seven are legal backgrounds. -/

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


theorem Ending.threshold {next yes no : Int64} (h : Ending w env shadow r loc lines last xs pc s m)
    (small : i ≤ 256) (value : s.get reg = .ofNat 64 i) (j : Nat) (bound : j ≤ 256)
    (cmp : Block.atInstruction pc s = .ok (.internal,located next (compared s reg (.ofNat 64 j))))
    (branch : ∀ t, Block.atInstruction next t =
      .ok (.internal,located (if t.ge then yes else no) t)) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (plain' : next ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ b, Ending w env shadow r loc lines last xs (if j ≤ i then yes else no)
      (compared s reg (.ofNat 64 j)) b ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨a,ha,sa⟩ := h.step (rs:=[]) Frame.refl.cmp cmp (gas+1) plain
  obtain ⟨b,hb,sb⟩ := ha.step (rs:=[]) .refl (branch _) gas plain'
  simp only [compared_ge,value,decide_eq_true_eq,word_le bound small] at hb
  exact ⟨b,hb,sa.trans sb⟩

def backgroundResult (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (bg : Option Nat) :=
  match bg with
  | none => success w env pending loc lines xs
  | some i =>
    if i < 8 then output (encoded ("\x1b[" ++ paintText 40 i)) (success w env pending loc lines xs)
    else failure w env pending loc

theorem background (h : Ending w env shadow r loc lines last xs textpc%L.background s m)
    (small : Small bg) (value : s.get .X5 = .ofNat 64 (code bg))
    (enough : 1400102 ≤ gas) :
    Matches (Related P) (backgroundResult w env pending loc lines xs bg)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional small value (textstep%L.background _)
    (fun t => textstep%L.background_4 t) k
  rw [run]
  cases bg with
  | none => exact next.resume (by omega)
  | some i =>
    rw [ite_eq_right (by simp)] at next
    obtain ⟨g,rfl⟩ := splitGas k 2
    have param : (compared s .X5 256).get .X5 = .ofNat 64 i := value
    obtain ⟨b,ha,path⟩ := next.threshold (i:=i) small.le param 8 (by decide)
      (textstep%L.background_8 _) (fun t => textstep%L.background_12 t) g
    rw [backgroundResult,path]
    split <;> rename_i valid
    · rw [ite_eq_right (by omega)] at ha
      obtain ⟨q,rfl⟩ := splitGas g 97
      obtain ⟨t,c,f,start,out⟩ := ha.literal startBG (q+91)
      obtain ⟨d,moved,sa⟩ := start.step (rs:=[.X3]) (Frame.refl.put (by decide))
        (textstep%L.background_32 _) (q+90)
      obtain ⟨e,base,sb⟩ := moved.step (rs:=[.X16]) (Frame.refl.put (by decide))
        (textstep%L.background_36 _) (q+89)
      obtain ⟨j,v,u,le,_,done,sc⟩ := paint base (dst:=textpc%L.background_44) (i:=i) (base:=40)
        (by omega) (by simp [get_put,f.reg _ (by decide : XReg.X5 ∉ [XReg.X0,.X30]),get_compared,value,code])
        (by simp [get_put]) (by decide) (textstep%L.background_40 _) q
      rw [encoded_append,output_append]
      erw [out,sa,sb,sc]
      exact output_match _ (output_match _ (done.jump (textstep%L.background_44 _) (by omega)))
    · rw [ite_eq_left (by omega)] at ha
      exact ha.illegal (by omega)

end GWBasic.Proofs.Text.Terminal
