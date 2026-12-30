import GWBasic.Proofs.Text.Loop.Name
import GWBasic.Proofs.Text.Control.Completion
import GWBasic.Proofs.Text.Listing.Correction

/-! A completed loop pops its frame. A comma continues the same NEXT on the remaining stack. A trailing syntax error can reopen the editor. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Live SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base count tagOf Parameters word)
open Entry.Store.Extended (CodeOK)
open Statement (Cursor Fragment delimiter)
open Expression (Input)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code Token spaces Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8}
  {fs : List Spec.Frame} {c : Counter} {P : Invariant}
open Entry.Flow.Loop (arguments add post leave keepParams evaluation)
variable {old : List Spec.Frame} {pending : Spec.Pending}
open Entry.Flow.Assignment (name)
open Entry.Flow.Loop (slotEq)
open Defaults (alpha)
open Expression (Path)

verify_text L.loopResult_20 .. L.loopResult_32

private theorem nextPC (cur : Cursor stop (packed xs) s) :
    ∃ t, Frame s t [] ∧ Path 3 textpc%L.loopResult_24 s
      (if head xs = 44 then textpc%L.nextLoop else textpc%L.afterStatement) t := by
  let t := compared s .X1 44
  have cmp := steps% L.loopResult_24 .. L.loopResult_28 from s
  have eq : t.equal = true ↔ head xs = 44 := by
    rw [show t = compared s .X1 44 from rfl,compared_eq,beq_iff_eq,
      show s.get .X1 = CPU.widen (head xs) from cur.head]
    exact Entry.Scan.byte_eq (v:=44)
  refine ⟨t,Frame.refl.cmp,?_⟩
  by_cases comma : head xs = 44
  · rw [ite_eq_left comma]
    rw [ite_eq_left (eq.mpr comma)] at cmp
    exact cmp.extend (by decide)
  rw [ite_eq_right comma]
  rw [ite_eq_right (mt eq.mp comma)] at cmp
  exact Expression.extendStep cmp (textstep%L.loopResult_32 _)

open Control.Stack in
theorem advance (ih : Seek P fs) (pending : Spec.Pending) (body : Code)
    (h : Active w env shadow loc lines (if head xs = 44 then textpc%L.nextLoop else textpc%L.afterStatement) s m)
    (stack : env.stack = fs) (src : SourceAt w shadow r s loc lines stop)
    (tail : After r xs ys) (cur : Cursor stop (packed xs) s) (enough : cost fs + 8000 ≤ gas) :
    Matches (Related P) (lift env (leave ⟨loc,body,lines⟩ ys fs (env.state w pending)))
      (Console.cycle .terminal gas (.running none m)) := by
  cases tail with
  | @more zs input suf tokens =>
    rw [ite_eq_left (by rfl)] at h
    change Cursor stop (44::packed zs) s at cur
    have size : (packed zs).length ≤ 1275 := Nat.le_trans
      (Entry.Flow.size_le (((List.suffix_cons _ _).trans suf).trans r.suffix)) (Statement.code_bound r.origin)
    have le := Entry.leading_le (packed zs)
    obtain ⟨g,t,u,left,ready,fr,next,path⟩ := Control.Path.callNext h cur (dst:=textpc%L.seekLoop)
      (textstep%L.nextLoop _) (gas:=gas) (need:=cost fs) (by omega)
    rw [tokens.bytes] at next
    rw [path,leave,tokens.source]
    exact ih pending env.stack ready stack (src.keep fr) input next left
  | done rest nc finish =>
    rw [ite_eq_right nc] at h
    rw [finish]
    exact src.resume ((row r.origin).ok.sub r.suffix.subset) rest h cur pending (by unfold cost at enough;omega)
  | bad _ nc unfinished bad =>
    rw [ite_eq_right nc] at h
    rw [bad]
    obtain ⟨_,_,_,le,_,_,ready,run⟩ := Control.Path.test Control.endTests h cur
      (need:=2000000) (gas:=gas) (by change 2000000+6 ≤ gas;unfold cost at enough;omega)
    rw [Control.badEnd _ unfinished] at ready
    rw [run]
    exact ready.syntaxError Control.Repair.correction pending le

theorem exhausted (ih : Seek P fs) (pending : Spec.Pending) (body : Code)
    (h : Active w env shadow loc lines textpc%L.loopResult_20 s m) (stack : env.stack = .loop c::fs)
    (src : SourceAt w shadow r s loc lines stop) (tail : After r xs ys) (cur : Cursor stop (packed xs) s)
    (ptr : s.get .X8 = .ofNat 64 (base fs.length)) (enough : cost fs + 8010 ≤ gas) :
    Matches (Related P) (lift env (leave ⟨loc,body,lines⟩ ys fs {env.state w pending with stack:=fs}))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 6
  obtain ⟨a,y,atA,site,next,step⟩ := pop h stack ptr src tail.suffix cur
    (dst:=textpc%L.loopResult_24) (textstep%L.loopResult_20 _) j
  obtain ⟨t,fr,n,le,path⟩ := nextPC next
  obtain ⟨k,rfl⟩ := splitGas j (0+n)
  obtain ⟨u,last,run⟩ := reach atA fr (path 0) k
  rw [step,run]
  exact advance (env:={env with stack:=fs}) ih pending body last rfl (site.keep fr) tail (next.keep fr) (by omega)

end GWBasic.Proofs.Text.Loop
