import GWBasic.Proofs.Text.Print.Values
import GWBasic.Proofs.Interactive.Format.Put
import GWBasic.Proofs.Interactive.Print.Width
import GWBasic.Proofs.Text.Expression.Segment

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq encoded Scratch)
open Control.Path (exec more)
open Kraken.AArch64 (MachineState XReg)
open Expression.Temps (At)
open Terminal (Width)
open Evaluation (FocusAt)
open Spec (Code Value)
open Statement (Fragment)
open Entry.Flow (head size)
open Entry.Scan.Extended hiding exec more
open Entry.Packed (Holds)
open Entry.Display (Printable)
open Expression (Path Stack)
open Spec.MBF (Precision unpack render)

variable {m u : MachineState} {s t : CPU.State} {n : Nat} {pc dst : Int64} {bs : List UInt8}
  {b : UInt8} {rs : List XReg} {p : Word} {c : Char} {x : String} {len : Nat} {loc : Option Nat}
  {k : Action.Done Unit} {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line}
  {stop : Nat} {xs : Code} {r : Fragment} {steps : List Nat} {v : Value}

/-! Integers use the decimal power in X21. The floating formatter leaves its magnitude in the scratch buffer. Both representations survive the margin check. -/

inductive Ready (s : CPU.State) : String → Prop where
  | integer {n k : Nat} (kind : s.get .X15 = 2) (small : n ≤ 65535)
      (w : Entry.Display.Width n k) (bound : k ≤ 4) (val : s.get .X16 = .ofNat 64 n)
      (power : s.get .X21 = .ofNat 64 (10^k)) : Ready s (toString n)
  | float {str : String} (kind : s.get .X15 ≠ 2) (out : Format.Output false str s) : Ready s str

theorem Ready.length (h : Ready s x) : x.length ≤ 21 := by
  cases h with
  | integer _ _ w bound => rw [w.count]; omega
  | float _ out => rw [← Entry.Flow.Printing.count out.print]; exact out.bound

theorem Ready.printable (h : Ready s x) : Printable (encoded x) := by
  cases h with
  | integer _ small => exact Entry.Display.unsigned_printable _ small
  | float _ out => exact out.print

abbrev needed : List XReg := [.X15,.X16,.X21,.X19,.X3]

theorem Ready.keep (h : Ready s x) (fr : Frame s t rs)
    (keep : ∀ r ∈ needed, r ∉ rs := by decide) : Ready t x := by
  cases h with
  | integer code small w bound val power =>
    exact .integer ((fr.reg _ (keep _ (by decide))).trans code) small w bound
      ((fr.reg _ (keep _ (by decide))).trans val) ((fr.reg _ (keep _ (by decide))).trans power)
  | float code out =>
    exact .float (by rw [fr.reg _ (keep _ (by decide))]; exact code)
      (out.frame fr (fun r hr => keep r (by simp [needed] at hr ⊢; grind)))

theorem asciiOutput (pr : Printable (encoded x)) : rendered x.toList = encoded x := by
  have eq : String.ofList (Entry.Reader.chars (encoded x)) = x := by
    apply String.toByteArray_inj.mp
    exact ByteArray.ext (Array.toList_inj.mp (Entry.Flow.Printing.asciiString pr))
  suffices ∀ bs, Printable bs → (Entry.Reader.chars bs).map displayChar = Entry.Reader.chars bs by
    rw [rendered,←eq,String.toList_ofList,this _ pr,eq]
  intro bs p
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have small : (Char.ofNat b.toNat).toNat < 128 := by rw [Entry.Reader.char_code];have := p b (by simp);omega
    change (Char.ofNat b.toNat :: Entry.Reader.chars bs).map _ = _
    rw [List.map_cons,ih (fun c h => p c (by simp [h])),displayChar,ite_eq_left small]
    rfl

theorem textOutput (h : Ready s v.magnitudeText) : rendered v.text.toList = encoded v.text := by
  apply asciiOutput
  rw [Value.text,Entry.encoded_append,Entry.encoded_append]
  exact ((show Printable (encoded (if v.negative then "-" else " ")) by
    split <;> unfold Printable <;> decide).append h.printable).append (by unfold Printable; decide)

/-! Run the integer measurement or decimal formatting path until the integer-row check. -/

verify_text L.measureInteger .. L.measureInteger_8

private theorem integer {z : Int16} (val : Holds s (.integer z)) :
    ∃ t, Path 30 textpc%L.measureInteger s textpc%L.checkIntegerRow t ∧
      Scratch 65408 s t Format.saved ∧ Ready t (toString z.toInt.natAbs) ∧
      t.get .X6 = .ofNat 64 (toString z.toInt.natAbs).length := by
  let n := z.toInt.natAbs
  have small : n ≤ 65535 := Nat.le_trans (Entry.Conversion.intBound z) (by decide)
  obtain ⟨k,bound,w⟩ := Entry.Display.digits16 small
  let a := (s.put .X16 (s.get .X17)).put .X30 textpc%L.measureInteger_8
  have fr : Frame s a [.X16,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have num : a.get .X16 = .ofNat 64 n := by
    unfold n
    rw [show a.get .X16 = s.get .X17 by simp [a,get_put],←val.2.2];simp
  obtain ⟨b,step,fb,len,power⟩ := Entry.Display.Extended.measure small w bound num 0
  rw [show CPU.returnPC a .X30 = textpc%L.measureInteger_8 by simp [CPU.returnPC,a,get_put];rfl] at step
  let t := b.put .X3 1
  have ft : Frame b t [.X3] := Frame.refl.put (by decide)
  refine ⟨t,?_,((Scratch.frame fr).trans (Scratch.frame fb)).trans (Scratch.frame ft),
    .integer ?_ small w bound ?_ ((ft.reg _ (by decide)).trans power),?_⟩
  · have path := steps% L.measureInteger .. L.measureInteger_4 from s
    exact ((path.add (Path.ofZero step)).add (.step (textstep%L.measureInteger_8 b))).extend (by omega)
  · rw [ft.reg _ (by decide),fb.reg _ (by decide),fr.reg _ (by decide)];exact val.2.1
  · rw [ft.reg _ (by decide),fb.reg _ (by decide),num]
  · change t.get .X6 = .ofNat 64 (toString n).length
    rw [w.count,ft.reg _ (by decide),len]

private theorem float {prec : Precision} {bits : Nat}
    (val : Entry.Packed.Number prec (unpack prec bits) s) (fit : bits < 2^(prec.width+8)) :
    ∃ t, Path 2667 textpc%L.item_56 s textpc%L.checkIntegerRow t ∧
      Scratch 65408 s t Format.saved ∧ Ready t (render prec bits false) ∧
      t.get .X6 = .ofNat 64 (render prec bits false).length := by
  let a := (s.put .X7 0).put .X30 textpc%L.item_64
  have fr : Frame s a [.X7,.X30] := (Frame.refl.put (by decide)).put (by decide)
  obtain ⟨g,t,lo,step,ft,out,len⟩ := Format.format (listing:=false) (val.frame fr) fit
    (by simp [a,get_put];rfl) 0
  rw [show CPU.returnPC a .X30 = textpc%L.item_64 by simp [CPU.returnPC,a,get_put];rfl] at step
  have keep := (Scratch.frame fr).trans ft
  have ne : t.get .X15 ≠ 2 := by rw [keep.reg _ (by decide),val.code];cases prec <;> decide
  rw [Entry.Flow.Printing.count out.print] at len
  refine ⟨t,?_,keep,.float ne out,len⟩
  have path := steps% L.item_56 .. L.item_60 from s
  exact (path.add (Path.segment (segment_exec step) (n:=2664) (by unfold Format.extra;omega))).add
    (.step (textstep%L.item_64 t))

theorem measure (val : Holds s v) :
    ∃ t, Path 2669 textpc%L.item_48 s textpc%L.checkIntegerRow t ∧
      Scratch 65408 s t Format.saved ∧ Ready t v.magnitudeText ∧
      t.get .X6 = .ofNat 64 v.magnitudeText.length := by
  let a := compared s .X15 2
  have fr : Frame s a [] := Frame.refl.cmp
  have path := steps% L.item_48 .. L.item_52 from s
  cases v with
  | integer z =>
    rw [ite_eq_left (by rw [compared_eq,val.2.1];rfl)] at path
    obtain ⟨t,run,ft,out,len⟩ := integer (val.frame fr)
    exact ⟨t,(path.add run).extend (by decide),(Scratch.frame fr).trans ft,out,len⟩
  | single f | double f =>
    rw [ite_eq_right (by rw [compared_eq,val.width_eq,Value.kind];decide)] at path
    obtain ⟨t,run,ft,out,len⟩ := float (val.frame fr).2 f.bits.toNat_lt
    exact ⟨t,path.add run,(Scratch.frame fr).trans ft,out,len⟩

/-- Both plain PRINT and PRINT USING keep the source below the formatter's
scratch space, independently of the active stack frame. -/
theorem limit {sp : Nat} (h : FocusAt sp w env shadow r loc lines stop n xs pc s m) : stop < 64000 := by
  cases h.source with
  | direct =>
    unfold Fragment.stop
    have := Statement.code_bound r.origin
    omega
  | stored pos =>
    have fits := (h.active.recordAt pos).fits
    rw [Entry.Store.Extended.record_length] at fits
    unfold Control.stop
    omega

theorem preserved {sp : Nat} (h : FocusAt sp w env shadow r loc lines stop n xs pc s m)
    (fr : Scratch 64000 s t Expression.Builtin.Str.fixed)
    (last : At n dst t u) (kept : CPU.PreservesUpper m.data u.data) :
    FocusAt sp w env shadow r loc lines stop n xs dst t u := by
  have low : Scratch 64000 s t Stack.statementRegs := fr.weaken (by decide) (by decide)
  refine ⟨h.ok,h.input,Stack.callerSource h.source low,
    Stack.callerActive h.active low last (Expression.Temps.Kept.upper (n:=n) kept),?_,
    last.area.count,h.capacity⟩
  have cur := h.cursor
  refine ⟨cur.fits,cur.size,low.low cur.data ?_,
    (fr.reg _ (by decide)).trans cur.ptr,(fr.reg _ (by decide)).trans cur.head⟩
  have := limit h
  have := cur.size
  rw [List.length_append,List.length_singleton]
  omega

end GWBasic.Proofs.Text.Print
