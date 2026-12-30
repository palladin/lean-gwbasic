import GWBasic.Proofs.Text.Loop.CompareName

/-! An empty NEXT is valid. Other operands have to start a scalar reference, including at a nested NEXT list comma. -/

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
open Entry (Writes)
open Entry.Flow.Loop (Data At arguments room span markRegs)
open Entry.Flow.Loop renaming counter → makeCounter
open Control.Stack (siteOf)
open Spec (Header)
open Expression (Path extendStep)
variable {p exit : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending}
open Entry.Flow.Loop (slotEq mismatch)
open Entry.Flow.Assignment (name)
open Defaults (alpha)
open Spec.Session (invalidCounter)


private def tests : List Entry.Test.Case :=
  [⟨.eq,0,textpc%L.initCounter⟩,⟨.eq,39,textpc%L.initCounter⟩,⟨.eq,58,textpc%L.initCounter⟩]

private theorem check : Entry.Test.Checks exec .X1 textpc%L.matchingNext_60 textpc%L.matchingNext_36 tests := by
  text_chain L.matchingNext_36 to L.matchingNext_60

private theorem emptyName (input : Input r xs) (done : delimiter (head xs)) :
    Spec.variable? (unpack xs) = none := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [head,packed,Statement.first_token,Statement.delimiter_tag input.ok] at done
    rcases done with rfl|rfl <;> rfl

theorem validate (a : HeaderAt w shadow env p hdr s i kind)
    (h : Searching w env shadow loc lines textpc%L.matchingNext_36 s m)
    (src : SourceAt w shadow r s loc lines stop) (input : Input r xs)
    (addr : bytesAt s (base env.stack.length+12) (word (positionOf stop xs)))
    (cur : Cursor stop (packed xs) s)
    (pending : Spec.Pending) (enough : cost env.stack + 87010 ≤ gas) :
    Matches (Related P) (checkExit env w pending p ⟨loc,unpack xs,lines⟩ hdr)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨t,fr,n,le,path⟩ := Path.test check s
  have branch : ∀ b : UInt8, Entry.Test.select textpc%L.matchingNext_60 (CPU.widen b) tests =
      if delimiter b then textpc%L.initCounter else textpc%L.matchingNext_60 := by decide +kernel
  rw [show s.get .X1 = CPU.widen (head xs) from cur.head,branch] at path
  change n ≤ 6 at le
  obtain ⟨g,rfl⟩ := splitGas gas (0+n)
  obtain ⟨u,last,eq⟩ := h.reach fr (path 0) g
  rw [eq]
  by_cases done : delimiter (head xs)
  · rw [ite_eq_left done] at last
    have empty := emptyName input done
    rw [checkExit,ite_eq_right (by rw [invalidCounter_iff input];simp [done]),
      ite_eq_right (by simp [mismatch,empty])]
    refine beginLoop (a.keep fr) last (src.keep fr) input (addr.same fr.mem) ?_ ?_ (cur.keep fr)
      pending (by omega)
    · intros x ts read;rw [empty] at read;cases read
    · rw [arguments,empty]
      exact After.ofTail input.toTail (.inl input.aligned)
  rw [ite_eq_right done] at last
  by_cases yes : alpha (head xs)
  · exact compareName (a.keep fr) last (src.keep fr) input (addr.same fr.mem)
      (cur.keep fr) yes pending (by omega)
  obtain ⟨v,f,k,limit,run⟩ := Scalar.reject (cur.keep fr) yes (dst:=textpc%L.matchingNext_64)
    (textstep%L.matchingNext_60 _)
  obtain ⟨j,rfl⟩ := splitGas g (0+k)
  obtain ⟨_,bad,step⟩ := last.reach f (run 0) j
  rw [step,checkExit,ite_eq_left ((invalidCounter_iff input).mpr ⟨done,yes⟩)]
  exact bad.syntaxError pending (by unfold cost at enough;omega)

end GWBasic.Proofs.Text.Loop
