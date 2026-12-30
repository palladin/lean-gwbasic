import GWBasic.Proofs.Text.Print.Decimal
import GWBasic.Proofs.Text.Expression.Segment

/-! Run the integer measurement or decimal formatting path until the integer-row check. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Control.Path (exec more)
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
open Entry.Scan.Extended hiding exec more
open Entry.Packed (Holds signWord)
open Entry.Display (Printable)
open Expression (Path Stack)
open Spec.MBF (Precision unpack render)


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

theorem limit (h : Focus w env shadow r loc lines stop n xs pc s m) : stop < 64000 := by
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

theorem preserved (h : Focus w env shadow r loc lines stop n xs pc s m)
    (fr : Scratch 64000 s t Expression.Builtin.Str.fixed)
    (last : At n dst t u) (kept : CPU.PreservesUpper m.data u.data) :
    Focus w env shadow r loc lines stop n xs dst t u := by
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
