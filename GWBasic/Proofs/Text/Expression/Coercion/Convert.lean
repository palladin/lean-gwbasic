import GWBasic.Proofs.Text.Expression.Coercion.Check

/-! Invoke convert in a real stack frame. Conversion can jump to overflow before the frame is released. -/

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


verify_text L.asInteger_20 .. L.asInteger_20

theorem numericOverflow (h : x.coerceTo .integer = .error .overflow) :
    numeric x = .error .overflow := by
  unfold Value.coerceTo at h
  unfold numeric
  cases eq : x.convert .integer with
  | none => rfl
  | some a => rw [eq] at h;contradiction

theorem converted (h : At n textpc%L.asInteger_12 s m) (sp : Space m.data p)
    (lo : 196608 + 16 ≤ p) (val : Holds s x) (width : s.get .X8 = 2)
    (link : CPU.returnPC s .X30 = dst) (cut : region.cut dst = true) (gas : Nat) :
    Run n p dst (numeric x) gas (gas+368) textpc%L.asInteger_12 s m := by
  obtain ⟨a,ha,sa,ka,slot,ea⟩ := Calls.saveLink h sp lo (gas+366)
  let u := s.put .X30 (textpc%L.asInteger_24 : Int64).toUInt64.toBitVec
  have fu : Frame s u [.X30] := Frame.refl.put (by decide)
  obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.asInteger_20 s) (gas+365)
  have dest : u.get .X8 = Entry.Packed.width .integer := (fu.reg _ (by decide)).trans width
  obtain ⟨g,t,pc,le,path,fr,result⟩ := convert (val.frame fu) dest (gas+14)
  have ret : CPU.returnPC u .X30 = textpc%L.asInteger_24 := by
    unfold CPU.returnPC u;rw [get_put,ite_eq_left rfl]
  rw [ret] at result
  have f : Frame s t regs := (fu.weaken (by decide)).trans (fr.weaken (by decide))
  rcases result with ⟨rfl,stage⟩|⟨rfl,bad⟩
  · obtain ⟨j,rfl⟩ := splitGas g 14
    obtain ⟨d,hd,kd,ed⟩ := scanned hb path
    have high := kb.trans kd
    have hi := sp.upper
    have offset : p-16+16 = p := by omega
    obtain ⟨z,hz,sz,kz,ez⟩ := Calls.restoreLink hd (sa.keep high) (by omega)
      (slot.keep (by omega) high) h.rep.safe.lr (j+12)
    rw [offset] at sz kz
    let a' := t.put .X30 (s.get .X30)
    have fa : Frame t a' [.X30] := Frame.refl.put (by decide)
    have old : CPU.returnPC a' .X30 = dst := by
      unfold CPU.returnPC a';rw [get_put,ite_eq_left rfl];exact link
    obtain ⟨_,l,q,final,v,w,ge,fv,atW,sw,kw,exit,ew⟩ := check hz sz (stage.frame fa) old cut j
    exact ⟨h,l,q,final,v,w,by omega,(f.trans (fa.weaken (by decide))).trans fv,atW,sw,
      ((ka.trans (.upper high)).trans kz).trans kw,exit,
      ea.trans (eb.trans (ed.trans (ez.trans ew)))⟩
  · obtain ⟨d,hd,kd,ed⟩ := scanned hb path
    rw [numericOverflow bad]
    exact ⟨h,g,_,_,_,_,by omega,f,hd,sa.keep (kb.trans kd),ka.trans (.upper (kb.trans kd)),
      .error,ea.trans (eb.trans ed)⟩

end Coercion

end GWBasic.Proofs.Text.Expression
