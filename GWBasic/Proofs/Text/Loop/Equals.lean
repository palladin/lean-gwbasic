import GWBasic.Proofs.Text.Loop.ReadStart
import GWBasic.Proofs.Text.Scalar.Call
import GWBasic.Proofs.Text.Scalar.Invalid

/-! The counter must be followed by an equals sign. Reading its name and the equals sign leaves at most 252 source tokens after FOR. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Tokens)
open Entry (Frame get_put compared compared_eq located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow.Loop (At span narrowBytes)
open Entry.Flow.Stack (base)
open Entry.Flow.Assignment (name)
open Entry.Packed (Holds width)
open Entry.Scan.Extended.Conversion (startSite limitSite stepSite)
open Statement (Fragment delimiter)
open Expression (Input args rest budget Caller)
open Expression.Temps (skipCost)
open Evaluation (Focus)
open Spec (Code Token spaces Value NumericType Datum Variable)
open Spec.Session (lift perform invalidCounter)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env e : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n depth : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys raw : Code} {i : Fin 26} {kind : NumericType}
  {P : Invariant} {pending : Spec.Pending} {start bound stride v : Value}


open Control (SourceAt)
open Expression.Temps (Kept Count)
open Statement (Cursor)
open Entry.Store.Extended (CodeOK)

theorem badHeader {p : Spec.Cursor}
    (no : ∀ v ts, Spec.variable? xs ≠ some (v,.char '=' :: ts)) :
    header env w pending p xs = lift env (Spec.report .terminal (env.state w pending) p.line .syntaxError) := by
  rw [header,Spec.Session.bounds]
  split
  · rename_i v ts eq
    exact False.elim (no _ _ eq)
  · rfl

theorem rhs (ok : CodeOK r.encoded.body)
    (h : Active w env shadow loc lines textpc%L.forLoop_20 s m)
    (src : SourceAt w shadow r s loc lines stop) (cur : Cursor stop (packed (.char '=' :: ys)) s)
    (count : Count m.data 0) (parsed : Scalar.Parsed r xs (.char '=' :: ys) i kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (len : (args xs).length ≤ 254)
    (pending : Spec.Pending) (enough : 131950000 ≤ gas) :
    Matches (Related P) (header env w pending ⟨loc,rest xs,lines⟩ (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨input,used,hi⟩ := parsed.punct (by decide)
  have read := parsed.read
  rw [hi] at read
  have machine : Expression.Temps.At 0 textpc%L.forLoop_20 s m := ⟨h.here.rep,Expression.Temps.Area.live h count⟩
  have cost := Evaluation.skipNext parsed.tail
  obtain ⟨g,rfl⟩ := splitGas gas (skipCost ys)
  obtain ⟨t,u,fr,last,c,upper,eq⟩ := machine.next parsed.tail.toTokens.tail (b:=61) cur
    (dst:=textpc%L.forLoop_24) (textstep%L.forLoop_20 _) g
  have short := used.shorter
  have len' := parsed.used.shorter
  have ready : Focus w env shadow r loc lines stop 0 (spaces ys) textpc%L.forLoop_24 t u :=
    ⟨ok,input,src.keep fr,(Kept.upper (n:=0) upper).active fr h last,c,last.area.count,by omega⟩
  rw [eq,headerEq _ read,←parsed.used.next,←used.next]
  exact readStart ready ((fr.reg _ (by decide)).trans dest) (Expression.trimmed parsed.tail.toTokens.tail).symm
    pending (by have := input.bytes;change 2328135+0+500000*(args (spaces ys)).length+5*size (spaces ys)+3600000+67 ≤ g;omega)


theorem afterName (ok : CodeOK r.encoded.body)
    (h : Active w env shadow loc lines textpc%L.forLoop_8 s m)
    (src : SourceAt w shadow r s loc lines stop) (cur : Cursor stop (packed ys) s)
    (count : Count m.data 0) (parsed : Scalar.Parsed r xs ys i kind)
    (dest : s.get .X19 = .ofNat 64 (slot i kind)) (len : (args xs).length ≤ 254)
    (pending : Spec.Pending) (enough : 131950003 ≤ gas) :
    Matches (Related P) (header env w pending ⟨loc,rest xs,lines⟩ (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  let t := compared (s.put .X2 (s.get .X19)) .X1 61
  have machine : Expression.Temps.At 0 textpc%L.forLoop_8 s m := ⟨h.here.rep,Expression.Temps.Area.live h count⟩
  have fr : Frame s t [.X2] := (Frame.refl.put (by decide)).cmp
  have pos : t.get .X2 = .ofNat 64 (slot i kind) := by simp [t,Entry.get_compared,get_put,dest]
  have cmp : t.equal = true ↔ head ys = 61 := by
    simp only [t,compared_eq,get_put,reduceCtorEq,ite_false,cur.head,beq_iff_eq]
    exact Entry.Scan.byte_eq (v:=61)
  obtain ⟨k,rfl⟩ := splitGas gas 3
  have path := steps% L.forLoop_8 .. L.forLoop_16 from s
  obtain ⟨g,u,low,last,kept,eq⟩ := machine.walk path k
  have ready := (Kept.upper (n:=0) kept).active fr h last
  rw [eq]
  change Active _ _ _ _ _ (if !t.equal then textpc%L.syntax else textpc%L.forLoop_20) t u at ready
  by_cases found : head ys = 61
  · rw [ite_eq_right (by rw [cmp.mpr found];decide)] at ready
    obtain ⟨ts,rfl⟩ : ∃ ts, ys = .char '=' :: ts := Control.Path.symbol parsed.tail.toTokens found
    exact rhs ok ready (src.keep fr) (Control.Reference.keep cur fr) last.area.count parsed pos len pending (by omega)
  rw [ite_eq_left (by rw [Bool.eq_false_iff.mpr (mt cmp.mp found)];decide)] at ready
  rw [badHeader]
  · exact ready.syntaxError Control.Repair.correction pending (by omega)
  intro v ts eq
  rw [parsed.read] at eq
  exact found ((parsed.tail.toTokens.begins 61).mpr ⟨ts,(Prod.mk.inj (Option.some.inj eq)).2⟩)


theorem readHeader (h : Focus w env shadow r loc lines stop 0 xs textpc%L.forLoop_4 s m)
    (len : (args xs).length ≤ 254) (pending : Spec.Pending) (enough : 131960000 ≤ gas) :
    Matches (Related P) (header env w pending ⟨loc,rest xs,lines⟩ (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  by_cases letter : Defaults.alpha (head xs)
  · obtain ⟨k,t,ys,i,kind,le,fr,cur,parsed,pos,_,path⟩ := Scalar.read h.input h.cursor letter
      (pc:=textpc%L.forLoop_4) (dst:=textpc%L.forLoop_8) (textstep%L.forLoop_4 _)
    have := h.input.bytes
    obtain ⟨g,rfl⟩ := splitGas gas k
    obtain ⟨u,last,kept,eq⟩ := h.machine.path path g
    rw [eq]
    exact afterName h.ok ((Kept.upper (n:=0) kept).active fr h.active last) (h.source.keep fr) cur
      last.area.count parsed pos len pending (by omega)
  obtain ⟨g,t,u,left,last,_,eq⟩ := Scalar.badName h.active h.cursor letter
    (dst:=textpc%L.forLoop_8) (textstep%L.forLoop_4 _) (need:=2000000) (gas:=gas) (by omega)
  rw [eq,badHeader]
  · exact last.syntaxError Control.Repair.correction pending left
  exact fun v ts read => (Scalar.invalid h.input letter read).2 '=' (by simp) ts rfl

end GWBasic.Proofs.Text.Loop
