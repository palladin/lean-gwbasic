import GWBasic.Proofs.Text.Expression.Coercion.Range
import GWBasic.Proofs.Text.Expression.Calls.Recover

/-! The byte helper preserves the caller link around integer conversion. A failed range check exits with illegal function call. -/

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


verify_text L.asByte_8 .. L.asByte_8
verify_text L.asByte_32 .. L.asByte_32

theorem asByte (h : At n textpc%L.asByte s m) (sp : Space m.data p)
    (lo : 196608 + 32 ≤ p) (val : Returned s m.data v) (link : CPU.returnPC s .X30 = dst)
    (gas : Nat) :
    Run n p dst (byte v) gas (gas+380) textpc%L.asByte s m := by
  obtain ⟨a,ha,sa,ka,slot,ea⟩ := Calls.saveLink h sp (by omega) (gas+378)
  have arg : Returned s a.data v := by
    cases val with
    | num held => exact .num held
    | str tag str => exact .str tag (ka.string str)
  obtain ⟨_,i,q,pc,t,b,le,ft,hb,sb,kb,out,eb⟩ := callInteger ha sa (by omega) arg
    (dst := textpc%L.asByte_12) (textstep%L.asByte_8 _) (gas+6)
  have k := ka.trans (kb.extend (by omega))
  unfold byte
  cases eq : integer v with
  | error err =>
    rw [eq] at out
    cases out
    exact ⟨h,i,_,_,_,_,by omega,ft,hb,sb,k,.error,ea.trans eb⟩
  | ok z =>
    rw [eq] at out
    cases out with
    | ok held =>
      change Run n p dst (if 0 ≤ z.toInt ∧ z.toInt < 256 then .ok z else .error .illegal) _ _ _ _ _
      obtain ⟨j,rfl⟩ := splitGas i 3
      obtain ⟨q,fq,path⟩ := range held
      obtain ⟨l,d,ge,hd,kd,ed⟩ := hb.walk path j
      have fr := ft.trans (fq.weaken (by decide))
      by_cases good : 0 ≤ z.toInt ∧ z.toInt < 256
      case neg =>
        rw [ite_eq_right good] at hd ⊢
        exact ⟨h,l,_,_,_,_,by omega,fr,hd,sb.keep kd,k.trans (.upper kd),.error,
          ea.trans (eb.trans ed)⟩
      rw [ite_eq_left good] at hd ⊢
      have hi := sp.upper
      have offset : p-16+16 = p := by omega
      have read := slot.through (by omega) (kb.trans (.upper kd))
      obtain ⟨g,rfl⟩ := splitGas l 3
      obtain ⟨e,he,se,ke,ee⟩ := Calls.restoreLink hd (sb.keep kd) (by omega) read h.rep.safe.lr (g+1)
      rw [offset] at se ke
      let z' := q.put .X30 (s.get .X30)
      have fz : Frame q z' [.X30] := Frame.refl.put (by decide)
      have lr : CPU.returnPC z' .X30 = dst := by
        unfold CPU.returnPC z';rw [get_put,ite_eq_left rfl];exact link
      obtain ⟨u,last',ku,eu⟩ := he.step (textstep%L.asByte_32 z') g
      rw [lr] at last'
      exact ⟨h,g,_,_,_,_,by omega,fr.trans (fz.weaken (by decide)),last',se.keep ku,
        ((k.trans (.upper kd)).trans ke).trans (.upper ku),
        .ok ((held.frame fq).frame fz),ea.trans (eb.trans (ed.trans (ee.trans eu)))⟩

theorem callByte (h : At n pc s m) (sp : Space m.data p)
    (lo : 196608 + 32 ≤ p) (val : Returned s m.data v)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.asByte (s.put .X30 dst.toUInt64.toBitVec)))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    Run n p dst (byte v) gas (gas+381) pc s m := by
  obtain ⟨a,ha,ka,ea⟩ := h.step bl (gas+380) plain
  let t := s.put .X30 dst.toUInt64.toBitVec
  have f : Frame s t [.X30] := Frame.refl.put (by decide)
  have link : CPU.returnPC t .X30 = dst := by unfold CPU.returnPC t;rw [get_put,ite_eq_left rfl]
  exact Run.before h (asByte ha (sp.keep ka) lo (val.keep f ka) link gas)
    (f.weaken (by decide)) (.upper ka) ea

end Coercion

end GWBasic.Proofs.Text.Expression
