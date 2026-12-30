import GWBasic.Proofs.Text.Expression.Coercion.Convert
import GWBasic.Proofs.Text.Expression.Finish

/-! The asInteger helper checks the type before allocating space or attempting numeric conversion. -/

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


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Coercion

open Calls (Link Slot Space)
open Interactive.Entry.Packed (width)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended.Conversion (convert checkValue exitPC Stage Checked)
open Spec (Diagnostic Value)
variable {p q cap j : Nat} {next target : Int64} {x : Value} {z : Int16}


open Interactive.Entry (compared compared_eq)

verify_text L.asInteger .. L.asInteger_8

theorem asInteger (h : At n textpc%L.asInteger s m) (sp : Space m.data p)
    (lo : 196608 + 16 ≤ p) (val : Returned s m.data v) (link : CPU.returnPC s .X30 = dst)
    (cut : region.cut dst = true) (gas : Nat) :
    Run n p dst (integer v) gas (gas+371) textpc%L.asInteger s m := by
  let t := compared s .X15 1
  obtain ⟨a,ha,ka,ea⟩ := h.step (textstep%L.asInteger s) (gas+370)
  obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.asInteger_4 t) (gas+369)
  have f : Frame s t [] := Frame.refl.cmp
  have high := ka.trans kb
  cases val with
  | str tag slot =>
    rw [ite_eq_left (show t.equal = true by simp [t,compared_eq,tag])] at hb
    exact ⟨h,_,_,_,_,_,by omega,f.weaken (by decide),hb,sp.keep high,.upper high,.error,ea.trans eb⟩
  | num held =>
    have bad : t.equal ≠ true := by
      rw [show t.equal = (s.get .X15 == 1) from rfl,held.width_eq]
      cases Spec.Value.kind _ <;> decide
    rw [ite_eq_right bad] at hb
    obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.asInteger_8 t) (gas+368)
    let q := t.put .X8 2
    have fq : Frame s q [.X8] := (f.weaken (by decide)).put (by decide)
    have old : CPU.returnPC q .X30 = dst := by unfold CPU.returnPC;rw [fq.reg _ (by decide)];exact link
    exact Run.before h (converted hd (sp.keep (high.trans kd)) lo (held.frame fq)
      (by simp [get_put]) old cut gas) (fq.weaken (by decide)) (.upper (high.trans kd)) (ea.trans (eb.trans ed))

theorem callInteger (h : At n pc s m) (sp : Space m.data p)
    (lo : 196608 + 16 ≤ p) (val : Returned s m.data v)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.asInteger (s.put .X30 dst.toUInt64.toBitVec)))
    (gas : Nat) (cut : region.cut dst = true := by decide +kernel)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    Run n p dst (integer v) gas (gas+372) pc s m := by
  obtain ⟨a,ha,ka,ea⟩ := h.step bl (gas+371) plain
  let t := s.put .X30 dst.toUInt64.toBitVec
  have f : Frame s t [.X30] := Frame.refl.put (by decide)
  have link : CPU.returnPC t .X30 = dst := by unfold CPU.returnPC t;rw [get_put,ite_eq_left rfl]
  exact Run.before h (asInteger ha (sp.keep ka) lo (val.keep f ka) link cut gas)
    (f.weaken (by decide)) (.upper ka) ea

end Coercion

end GWBasic.Proofs.Text.Expression
