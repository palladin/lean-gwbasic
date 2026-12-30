import GWBasic.Proofs.Text.Print.Sign

/-! Integers emit digits from the measured power. Floating-point values emit a previously formatted byte buffer. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Entry.Extended.Diagnostic (Message exec more)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg}
open Expression.Temps (At)
open High (HasByte)

variable {d e : MachineData} {p q : Word} {cs ds : List Char} {c : Char} {x : String}
open Spec.Session (perform)
open Terminal (Width)
variable {cols col len : Nat} {loc : Option Nat} {k : Action.Done Unit}
open Expression (StringAt address)
open Evaluation (Focus)
open Spec (Code Datum Value)
open Statement (Fragment)
variable {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line}
  {stop : Nat} {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
open Entry.Flow (head packed size)
open Expression (args rest budget Input Success Top Consumed)
open Expression.Temps (skipCost)
open Spec (spaces)
open Spec.Session (lift)
variable {steps : List Nat} {raw tail : Code} {trailing : Bool} {v : Value}

open Entry (Scratch get_compared)
open Entry.Scan.Extended hiding exec more Message
open Entry.Packed (Holds signWord)
open Entry.Display (Printable)
open Expression (Path Stack)
open Spec.MBF (Precision unpack render)


abbrev digitRegs : List XReg := [.X0,.X16,.X20,.X21,.X22,.X27,.X28,.X30]

theorem magnitude (h : At n textpc%L.writeSign_4 s m) (ready : Ready s x) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t digitRegs ∧ At n textpc%L.numberSpace t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+154) (.running none m) = output (encoded x) (Console.cycle .terminal g (.running none u)) := by
  let a := compared s .X15 2
  have fr : Frame s a [] := Frame.refl.cmp
  obtain ⟨c,hc,kc,ec⟩ := h.step (textstep%L.writeSign_4 _) (gas+153)
  obtain ⟨d,hd,kd,ed⟩ := hc.step (textstep%L.writeSign_8 a) (gas+152)
  cases ready with
  | @integer i k kind small w bound value power =>
    rw [ite_eq_left (by rw [compared_eq,kind];rfl)] at hd
    let b := a.put .X30 textpc%L.numberSpace
    have link : Frame s b [.X30] := (fr.weaken (by decide)).put (by decide)
    obtain ⟨t,run,ft⟩ := Entry.Display.Extended.digits 0 small w bound
      ((link.reg _ (by decide)).trans value) ((link.reg _ (by decide)).trans power)
    rw [show CPU.returnPC b .X30 = textpc%L.numberSpace by simp [CPU.returnPC,b,get_put];rfl] at run
    obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.integerPart _) (gas+151)
    obtain ⟨g,fuel⟩ := splitGas (gas+151) (0+2+9*(k+1))
    obtain ⟨u,last,ku,eu⟩ := emitted he.rep run g
    refine ⟨g,t,u,by omega,(link.weaken (by decide)).trans (ft.weaken (by decide)),
      ⟨last,he.area.upper ku⟩,kc.trans (kd.trans (ke.trans ku)),?_⟩
    rw [ec,ed,ee,fuel,eu]
  | float kind out =>
    rw [ite_eq_right (by rw [compared_eq,beq_iff_eq];exact kind)] at hd
    let b := a.put .X30 textpc%L.writeSign_16
    have link : Frame s b [.X30] := (fr.weaken (by decide)).put (by decide)
    obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.writeSign_12 _) (gas+151)
    have buf := out.frame link
    obtain ⟨g,t,lo,run,ft⟩ := Format.putMagnitude buf.endAt buf.bytes buf.nonempty buf.bound (gas+1)
    rw [show CPU.returnPC b .X30 = textpc%L.writeSign_16 by simp [CPU.returnPC,b,get_put];rfl] at run
    obtain ⟨j,rfl⟩ := splitGas g 1
    unfold segment Entry.Scan.Extended.exec at run
    rw [Block.exit (region:=Entry.Scan.Extended.region) (pc:=textpc%L.writeSign_16) (by decide +kernel)] at run
    obtain ⟨q,hq,kq,_,eq⟩ := Block.emits (region:=Entry.Scan.Extended.region) he.rep run
    have ok : At n textpc%L.writeSign_16 t q := ⟨hq,he.area.upper kq⟩
    obtain ⟨u,last,ku,eu⟩ := ok.step (textstep%L.writeSign_16 _) j
    refine ⟨j,t,u,by omega,(link.weaken (by decide)).trans (ft.weaken (by decide)),
      last,kc.trans (kd.trans (ke.trans (kq.trans ku))),?_⟩
    rw [ec,ed,ee,eq,eu]

end GWBasic.Proofs.Text.Print
