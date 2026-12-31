import GWBasic.Proofs.Text.Expression.Coercion.Convert
import GWBasic.Proofs.Text.Expression.Finish
import GWBasic.Proofs.Text.Expression.Path
import GWBasic.Proofs.Text.Expression.Calls.Recover

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState)
open Statement (Fragment)
open Control (Correction)
open Spec (Code Datum)
open Interactive.Entry.Packed (Holds)
open Temps (At)
open Spec.Session (perform)
open Control.Reference (keep)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs : Code} {P : Invariant} {last : Nat} {a n need : Nat} {v : Datum}
  {pending : Spec.Pending} {k : Success} {st : Stack} {b : UInt8}

namespace Coercion

open Calls (Space)
open Interactive.Entry.Scan.Extended (region)
open Spec (Diagnostic Value)

variable {p q j : Nat} {next : Int64} {x : Value} {z : Int16}

/-! The asInteger helper checks the type before allocating space or attempting numeric conversion. -/

section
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

end

/-! Check the rounded integer sign and magnitude against the byte range. -/

section
open Interactive.Entry (compared compared_ge)
open Interactive.Entry.Packed (signWord)

verify_text L.asByte_12 .. L.asByte_20

theorem sign (val : Holds s (.integer z)) : (s.get .X23 != 0) = true ↔ z.toInt < 0 := by
  rw [val.1]
  by_cases neg : z < 0 <;> simp [signWord,Value.negative,neg] <;> simpa [Int16.lt_iff_toInt_lt] using neg

theorem range (val : Holds s (.integer z)) :
    ∃ t, Frame s t [] ∧ Path 3 textpc%L.asByte_12 s
      (if 0 ≤ z.toInt ∧ z.toInt < 256 then textpc%L.asByte_24 else textpc%L.illegal) t := by
  have p := Path.step (textstep%L.asByte_12 s)
  by_cases neg : z.toInt < 0
  · rw [ite_eq_left ((sign val).mpr neg)] at p
    rw [ite_eq_right (by omega)]
    exact ⟨s,.refl,p.extend (by decide)⟩
  rw [ite_eq_right (mt (sign val).mp neg)] at p
  let t := compared s .X17 256
  have q := (p.add (Path.step (textstep%L.asByte_16 s))).add (Path.step (textstep%L.asByte_20 t))
  have ge : t.ge = true ↔ 256 ≤ z.toInt := by
    rw [show t = compared s .X17 256 from rfl,compared_ge,decide_eq_true_eq,BitVec.le_def,val.2.2]
    change 256 ≤ z.toInt.natAbs ↔ 256 ≤ z.toInt
    omega
  by_cases big : 256 ≤ z.toInt
  · rw [ite_eq_left (ge.mpr big)] at q
    rw [ite_eq_right (by omega)]
    exact ⟨t,Frame.refl.cmp,q⟩
  rw [ite_eq_right (mt ge.mp big)] at q
  rw [ite_eq_left (by omega)]
  exact ⟨t,Frame.refl.cmp,q⟩

theorem valid (val : Holds s (.integer z)) (pos : 0 ≤ z.toInt) :
    s.get .X17 = BitVec.ofNat 64 z.toInt.toNat := by
  have eq : z.toInt.natAbs = z.toInt.toNat := by omega
  rw [←eq,←val.2.2,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end

/-! The byte helper preserves the caller link around integer conversion. A failed range check exits with illegal function call. -/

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

/-! Relate BL asByte to Datum.natural 255, including conversion overflow, a type mismatch and a rounded value outside the permitted range. -/

theorem byteBound (h : byte v = .ok z) : 0 ≤ z.toInt ∧ z.toInt < 256 := by
  unfold byte at h
  cases eq : integer v with
  | error err => rw [eq] at h;contradiction
  | ok x =>
    rw [eq] at h
    change (if 0 ≤ x.toInt ∧ x.toInt < 256 then Except.ok x else Except.error Diagnostic.illegal) =
      .ok z at h
    split at h
    · cases h;assumption
    · contradiction

theorem byteCall (repair : Correction P) (pending : Spec.Pending) (done : Action.Done Nat)
    (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (val : Returned s m.data v)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.asByte (s.put .X30 next.toUInt64.toBitVec)))
    (enough : need + 381 ≤ gas) (reserve : 2000000 ≤ need)
    (cont : ∀ {t u i g}, Top w env shadow r loc lines last dst st n xs next t u →
      t.get .X17 = BitVec.ofNat 64 i → i ≤ 255 → need ≤ g →
      Matches (Related P) (done env (env.state w pending) i)
        (Console.cycle .terminal g (.running none u)))
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (v.natural 255) done)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 381
  obtain ⟨_,g,q,final,t,u,le,fr,last',sp,kept,out,run⟩ := callByte h.machine (Space.live h)
    (by have := h.depth;omega) val bl j plain
  rw [run,byte_eq]
  cases eq : byte v with
  | error err =>
    rw [eq] at out
    cases out
    exact (kept.active h.active fr last' sp).fail repair err pending (by omega)
  | ok z =>
    rw [eq] at out
    cases out with
    | ok held =>
      have bounds := byteBound eq
      exact cont (Calls.recover h fr last' sp kept) (valid held bounds.1) (by omega) (by omega)

end Coercion
end GWBasic.Proofs.Text.Expression
