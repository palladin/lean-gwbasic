import GWBasic.Proofs.Text.Loop.Tail
import GWBasic.Proofs.Text.Expression.Segment

/-! NEXT re-reads the optional name after it finds the saved exit. FOR has already checked that the selected slot is the same. -/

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

end GWBasic.Proofs.Text.Loop
