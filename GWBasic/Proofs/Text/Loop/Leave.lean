import GWBasic.Proofs.Text.Loop.Tail
import GWBasic.Proofs.Text.Expression.Segment
import GWBasic.Proofs.Text.Control.Completion
import GWBasic.Proofs.Text.Listing.Correction

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active SourceAt)
open Entry (Frame compared compared_eq splitGas)
open Entry.Flow (packed head size)
open Entry.Flow.Stack (base Parameters)
open Statement (Cursor Fragment)
open Expression (Input Path)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState)
open Entry.Flow.Loop (arguments add post leave keepParams slotEq)
open Entry.Flow.Assignment (name)
open Defaults (alpha)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {dst : Int64} {r : Fragment}
  {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8} {fs : List Spec.Frame}
  {c : Counter} {P : Invariant} {pending : Spec.Pending}

/-! NEXT re-reads the optional name after it finds the saved exit. FOR has already checked that the selected slot is the same. -/

verify_text L.nextCounter_8 .. L.nextCounter_32

private def tests : List Entry.Test.Case :=
  [⟨.lt,65,textpc%L.increment⟩,⟨.ge,91,textpc%L.increment⟩]

private theorem check : Entry.Test.Checks exec .X1 textpc%L.nextCounter_24 textpc%L.nextCounter_8 tests := by
  text_chain L.nextCounter_8 to L.nextCounter_24

theorem readName (input : Input r xs) (cur : Cursor stop (packed xs) s)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (key : c.name = name i kind) (valid : MatchName c xs) :
    ∃ ys t, Frame s t Scalar.regs ∧ Cursor stop (packed ys) t ∧ After r ys (arguments (unpack xs)) ∧
      Path (31 + 5*size xs) textpc%L.nextCounter_8 s textpc%L.increment t := by
  obtain ⟨a,fa,start⟩ := Path.test check s
  have branch : ∀ b : UInt8, Entry.Test.select textpc%L.nextCounter_24 (CPU.widen b) tests =
      if alpha b then textpc%L.nextCounter_24 else textpc%L.increment := by decide +kernel
  rw [show s.get .X1 = CPU.widen (head xs) from cur.head,branch] at start
  by_cases yes : alpha (head xs)
  · rw [ite_eq_left yes] at start
    obtain ⟨n,t,ys,j,k,le,fr,next,parsed,reg,_,call⟩ :=
      Scalar.read input (cur.keep fa) yes (dst:=textpc%L.nextCounter_28) (textstep%L.nextCounter_24 _)
    have f : Frame s t Scalar.regs := (fa.weaken (by decide)).trans fr
    have same := slotEq.mpr ((valid _ _ parsed.raw).trans key)
    have test := steps% L.nextCounter_28 .. L.nextCounter_32 from t
    rw [ite_eq_right (by simp [compared_eq,reg,f.reg .X2 (by decide),dest,same])] at test
    refine ⟨ys,compared t .X19 (t.get .X2 <<< 0),f.cmp,next.keep Frame.refl.cmp,?_,?_⟩
    · rw [arguments,parsed.raw]
      exact After.ofTail parsed.tail parsed.edge
    · have read := Path.ofZero call
      exact ((start.add read).add test).extend (by change 4+n+2 ≤ _;omega)
  rw [ite_eq_right yes] at start
  exact ⟨xs,a,fa.weaken (by decide),cur.keep fa,noName input yes,start.extend (by change 4 ≤ _;omega)⟩

def Increment (P : Invariant) : Prop :=
  ∀ {fs}, Seek P fs →
  ∀ {w env shadow loc lines r stop xs s m gas c i kind} (pending : Spec.Pending) (body tail : Code),
    Active w env shadow loc lines textpc%L.increment s m → env.stack = .loop c::fs →
    SourceAt w shadow r s loc lines stop → After r xs tail → Cursor stop (packed xs) s →
    s.get .X8 = .ofNat 64 (base fs.length) → s.get .X2 = .ofNat 64 (slot i kind) →
    Parameters c s (base fs.length) i kind → cost fs + 80000 ≤ gas →
    Matches (Related P) (lift env (Spec.evaluate .terminal (env.state w pending) loc
      (add (env.state w pending) c) (post ⟨loc,body,lines⟩ tail c fs)))
      (Console.cycle .terminal gas (.running none m))

theorem matched (inc : Increment P) : Matched P := by
  intro fs ih w env shadow loc lines r stop xs s m gas c i k pending h stack src input cur ptr tag params valid enough
  obtain ⟨a,step,fa,dest⟩ := Entry.Flow.Loop.Extended.decode tag 0
  obtain ⟨ys,t,ft,next,tail,read⟩ := readName input (keep cur fa) dest params.name valid
  have f : Frame s t (.X0 :: .X2 :: Scalar.regs) := (fa.weaken (by decide)).trans (ft.weaken (by decide))
  obtain ⟨n,lim,path⟩ := (Path.ofZero step).add read
  have bound : size xs ≤ 1275 := Nat.le_trans (Entry.Flow.size_le (input.suffix.trans r.suffix))
    (Statement.code_bound r.origin)
  obtain ⟨g,rfl⟩ := splitGas gas (0+n)
  obtain ⟨u,last,eq⟩ := reach h f (path 0) g
  rw [eq]
  exact inc ih pending (unpack xs) _ last stack (src.keep f) tail next ((f.reg _ (by decide)).trans ptr)
    ((ft.reg _ (by decide)).trans dest) (keepParams params f) (by omega)

/-! A completed loop pops its frame. A comma continues the same NEXT on the remaining stack. A trailing syntax error can reopen the editor. -/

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
