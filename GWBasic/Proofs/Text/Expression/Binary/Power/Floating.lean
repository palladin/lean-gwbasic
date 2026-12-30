import GWBasic.Proofs.Text.Expression.Binary.Power.Save

/-! Correctness of the entire noninteger exponent path, including independent conversion warnings for both operands. -/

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


open Interactive.Entry.Scan.Extended.Conversion (baseSite exponentSite)

theorem exponent (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.powerSave s m)
    (single : x.kind = .single) (val : Holds s x) (rhs : Other s y) (flt : y.kind ≠ .integer)
    (enough : budget st xs + 25064 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (evaluated ((y.coerceTo .single).bind (real x))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 8
  let p := st.sp - 32
  have depth := h.depth
  have old : p+32 = st.sp := by unfold p;omega
  have lo : 196608 ≤ p := by omega
  have ready : Space m.data (p+32) := by rw [old];exact Space.live h
  have hi := ready.upper
  obtain ⟨g,t,u,le,ft,atU,sp,mem,saved,held,width,first⟩ := save h.machine
    ready lo single val rhs i
  obtain ⟨j,rfl⟩ := splitGas g 403
  obtain ⟨g',v,b,y',bs,le',fv,atB,upper,held',cv,col,second⟩ :=
    convert atU held width ((ft.reg _ (by decide)).trans h.active.column) exponentSite j
  have inv := polarity flt cv.value
  rw [←inv] at saved
  obtain ⟨_,l,ep,z,a,bound,fz,last,sp',mem',exit,eq⟩ :=
    realRun atB (sp.keep upper) hi (saved.keep lo hi upper)
      single cv.kind held' (need := budget st xs + 65) (gas := g') (by omega)
  have f : Frame s z (.X13 :: regs) := ((ft.weaken (by decide)).trans
    (fv.weaken (by decide))).trans (fz.weaken (by decide))
  have preserved := (mem.trans (.upper upper)).trans mem'
  rw [old] at sp' preserved
  have top := Calls.recoverAt h f last sp' preserved (margin env bs) (marginBound env bs)
    ((fz.reg _ (by decide)).trans col)
  rw [cv.result,first,second,eq]
  exact Entry.output_match _ (deliver repair pending k top exit bound cont)

theorem floating (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.realPower s m)
    (val : Holds s x) (rhs : Other s y) (flt : y.kind ≠ .integer) (width : s.get .X8 = 4)
    (enough : budget st xs + 25467 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated (eval x y)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have src : eval x y = (x.coerceTo .single).bind (fun a => (y.coerceTo .single).bind (real a)) := by
    cases y with
    | integer => exact False.elim (flt rfl)
    | single | double => rfl
  obtain ⟨i,rfl⟩ := splitGas gas 403
  obtain ⟨g,t,u,x',bs,le,fr,after,upper,held,cv,col,eq⟩ :=
    convert h.machine val width h.active.column baseSite i
  rw [src,cv.result,eq]
  exact Entry.output_match _ (exponent repair pending k (h.update fr after upper _ (marginBound env bs) col) cv.kind held
    (rhs.frame fr) flt (by omega) cont)

end GWBasic.Proofs.Text.Expression.Binary.Power
