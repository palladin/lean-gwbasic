import GWBasic.Proofs.Text.Expression.Binary.Power.Coerce

/-! Save the converted base and both signs in the new frame. Move the original exponent into the primary operand registers. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code Value)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {op : Infix} {left right : Datum}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


open Spec (Evaluation)
open Spec.MBF (magnitude)
open Calls (Slot Space)
open Spec.Power
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended renaming more → scanStep, exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic (Outcome regs)
variable {p count bits : Nat} {base acc : Spec.Power.Binary} {rs : List XReg}
variable {ans : Evaluation Value} {neg : Bool} {cost : Nat}
open Spec.MBF (Magnitude)
variable {v : Magnitude}
open Interactive.Entry.Scan.Extended.Conversion (Site)
open Interactive.Entry.Scan.Extended.Conversion renaming callRegs → convScratch
open Interactive.Entry.Arithmetic (Other)


theorem prepareExponent (other : Other s y) :
    ∃ t, Frame s t [.X17,.X14,.X15,.X23,.X8] ∧ Holds t y ∧ t.get .X8 = 4 ∧
      Path 5 textpc%L.powerSave_12 s textpc%L.powerSave_32 t := by
  have p := steps% L.powerSave_12 .. L.powerSave_28 from s
  refine ⟨_,?_,⟨?_,?_⟩,?_,p⟩
  · keep_registers
  · simp [get_put,other.sign]
  · have code := other.code
    have mag := other.man
    have expo := other.expo
    cases y with
    | integer z => exact ⟨by simp [get_put,code];rfl,by simp [get_put];exact mag⟩
    | single z | double z =>
      exact ⟨by simp [get_put,code];rfl,by simp [get_put];exact expo (by intro h;cases h),by simp [get_put];exact mag⟩
  · simp [get_put]

theorem save (h : At n textpc%L.powerSave s m) (sp : Space m.data (p+32))
    (lo : 196608 ≤ p) (single : x.kind = .single) (val : Holds s x)
    (other : Other s y) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X17,.X14,.X15,.X23,.X8] ∧ At n textpc%L.powerSave_32 t u ∧
      Space u.data p ∧ Calls.Preserved (p+32) m.data u.data ∧ FrameData u.data p x y.negative ∧
      Holds t y ∧ t.get .X8 = 4 ∧ Console.cycle .terminal (gas+8) (.running none m) =
        Console.cycle .terminal g (.running none u) := by
  have hi := sp.upper
  have sub := Calls.sub (off := 32) sp (by omega) textpc%L.powerSave
  rw [Nat.add_sub_cancel] at sub
  obtain ⟨b,hb,sb,kb,_,eb⟩ := Calls.adjust (cap := p+32) h sp lo (by omega)
    (by have := sp.aligned;omega) sub (gas+7)
  obtain ⟨c,hc,sc,kc,l,r,_,ec⟩ := Calls.store hb sb .X17 .X14 0 (cap := p+32) (by omega) hi (gas+6)
  obtain ⟨d,hd,sd,kd,sign,flag,retain,ed⟩ := Calls.store hc sc .X23 .X3 16 (cap := p+32) (by omega) hi (gas+5)
  obtain ⟨num,_⟩ := Entry.Scan.Extended.Arithmetic.number (p := .single) val single
  have mant : s.get .X17 = BitVec.ofNat 64 (magnitude x).m := by
    rw [←num.mantissa,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [mant] at l
  rw [num.exponent] at r
  rw [val.1] at sign
  rw [other.sign] at flag
  have data : FrameData d.data p x y.negative :=
    ⟨retain _ _ (by omega) (by omega) l,retain _ _ (by omega) (by omega) r,sign,flag⟩
  obtain ⟨t,fr,held,width,path⟩ := prepareExponent other
  obtain ⟨g,u,le,hu,ku,eu⟩ := hd.walk path gas
  exact ⟨_,_,_,le,fr,hu,sd.keep ku,((kb.trans kc).trans kd).trans (.upper ku),data.keep lo hi ku,
    held,width,eb.trans (ec.trans (ed.trans eu))⟩

end GWBasic.Proofs.Text.Expression.Binary.Power
