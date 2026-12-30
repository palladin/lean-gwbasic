import GWBasic.Proofs.Text.Expression.Coercion.Run

/-! The final range check accepts both signed endpoints, canonicalizes zero and returns to the saved caller. -/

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


verify_text L.asInteger_32 .. L.asInteger_32

theorem exit (out : Entry.Scan.Extended.Conversion.Result t (x.coerceTo .integer)) :
    Exit p dst (numeric x) p (exitPC (x.coerceTo .integer) dst) t := by
  unfold Value.coerceTo at out ⊢
  unfold numeric
  cases eq : x.convert .integer with
  | none => exact .error
  | some a =>
    rw [eq] at out
    have := converted_kind eq
    cases a with
    | single | double => contradiction
    | integer y =>
      rcases out with err | checked
      · contradiction
      cases checked with
      | ordinary val _ => exact .ok val

theorem check (h : At n textpc%L.asInteger_32 s m) (sp : Space m.data p)
    (val : Stage s (x.coerceTo .integer)) (link : CPU.returnPC s .X30 = dst)
    (cut : region.cut dst = true) (gas : Nat) :
    Run n p dst (numeric x) gas (gas+12) textpc%L.asInteger_32 s m := by
  obtain ⟨b,hb,kb,first⟩ := h.step (textstep%L.asInteger_32 s) (gas+11)
  obtain ⟨g,t,le,path,fr,result⟩ := checkValue val gas
  rw [link] at path
  have final : region.cut (exitPC (x.coerceTo .integer) dst) = true := by
    cases x.coerceTo .integer <;> first | exact cut | exact (by decide +kernel : region.cut textpc%L.overflow = true)
  obtain ⟨u,last',ku,second⟩ := scanned hb path final
  have upper := kb.trans ku
  exact ⟨h,g,_,_,_,_,le,fr.weaken (by decide),last',sp.keep upper,.upper upper,
    exit result,first.trans second⟩

end Coercion

end GWBasic.Proofs.Text.Expression
