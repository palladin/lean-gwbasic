import GWBasic.Proofs.Text.Expression.Calls.LinkFrame
import GWBasic.Proofs.Text.Expression.Scanned
import GWBasic.Proofs.Interactive.Conversion.Calls
import GWBasic.Proofs.Spec.Numeric

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Temps (At)
open Control.Reference (keep)

variable {w : Spec.Workspace} {pc dst : Int64} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {gas : Nat} {a n need : Nat} {v : Datum} {k : Success} {b : UInt8}

namespace Coercion

open Calls (Space)
open Interactive.Entry.Packed (width)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended.Conversion (convert checkValue exitPC Stage)
open Spec (Diagnostic Value)

variable {p q j : Nat} {next : Int64} {x : Value} {z : Int16}

/-! Model both exits from the integer helpers. A successful call restores SP. A diagnostic may abandon a nested frame. -/

section
abbrev Answer := Except Diagnostic Int16

def numeric (x : Value) : Answer :=
  match x.convert .integer with
  | some (.integer z) => .ok z
  | _ => .error .overflow

def integer : Datum → Answer
  | .str _ => .error .typeMismatch
  | .num x => numeric x

def byte (v : Datum) : Answer := do
  let z ← integer v
  if 0 ≤ z.toInt ∧ z.toInt < 256 then return z
  throw .illegal

def asInt (a : Answer) : Spec.Action Int :=
  match a with
  | .ok z => pure z.toInt
  | .error d => throw (.basic d)

def asNat (a : Answer) : Spec.Action Nat :=
  match a with
  | .ok z => pure z.toInt.toNat
  | .error d => throw (.basic d)

theorem integer_eq (v : Datum) : v.integer = asInt (integer v) := by
  cases v with
  | str => rfl
  | num x =>
    change (do
      let some (.integer z) := x.convert .integer | throw (.basic .overflow)
      return z.toInt : Spec.Action Int) = asInt (numeric x)
    unfold numeric
    cases x.convert .integer with
    | none => rfl
    | some a => cases a <;> rfl

theorem byte_eq (v : Datum) : v.natural 255 = asNat (byte v) := by
  rw [Datum.natural,integer_eq]
  unfold byte
  cases integer v with
  | error => rfl
  | ok z =>
    change (do
      Spec.Action.expect (0 ≤ z.toInt && z.toInt ≤ 255) .illegal
      return z.toInt.toNat : Spec.Action Nat) =
      asNat (if 0 ≤ z.toInt ∧ z.toInt < 256 then .ok z else .error .illegal)
    have bound : (decide (0 ≤ z.toInt) && decide (z.toInt ≤ 255)) = true ↔
        0 ≤ z.toInt ∧ z.toInt < 256 := by simp;omega
    split
    · rename_i h;rw [bound.mpr h];rfl
    · rename_i h;rw [Bool.eq_false_iff.mpr (mt bound.mp h)];rfl

abbrev regs : List XReg := [.X30,.X8,.X0,.X14,.X15,.X17,.X19,.X20,.X21,.X22,.X23]

inductive Exit (p : Nat) (dst : Int64) : Answer → Nat → Int64 → CPU.State → Prop
  | ok {x : Int16} {s : CPU.State} (val : Holds s (.integer x)) : Exit p dst (.ok x) p dst s
  | error {d : Diagnostic} {q : Nat} {s : CPU.State} : Exit p dst (.error d) q (Control.failure d) s

def Run (n p : Nat) (dst : Int64) (ans : Answer) (need gas : Nat) (pc : Int64)
    (s : CPU.State) (m : MachineState) : Prop :=
  At n pc s m ∧ ∃ g q final t u, need ≤ g ∧ Frame s t regs ∧ At n final t u ∧ Space u.data q ∧
    Calls.Preserved p m.data u.data ∧ Exit p dst ans q final t ∧
    Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u)

variable {ans : Answer}

theorem Run.before (start : At n pc s m) (h : Run n p dst ans need j next t u) (f : Frame s t regs)
    (k : Calls.Preserved p m.data u.data)
    (eq : Console.cycle .terminal gas (.running none m) = Console.cycle .terminal j (.running none u)) :
    Run n p dst ans need gas pc s m := by
  obtain ⟨_,g,q,final,z,b,le,fr,last',sp,kept,exit,same⟩ := h
  exact ⟨start,g,q,final,z,b,le,f.trans fr,last',sp,k.trans kept,exit,eq.trans same⟩

end

/-! The final range check accepts both signed endpoints, canonicalizes zero and returns to the saved caller. -/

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

/-! Invoke convert in a real stack frame. Conversion can jump to overflow before the frame is released. -/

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
