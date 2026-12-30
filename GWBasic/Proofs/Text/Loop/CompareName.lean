import GWBasic.Proofs.Text.Loop.Commit

/-! Check the spelling and numeric kind of an explicit NEXT counter before installing its frame. -/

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


verify_text L.matchingNext_36 .. L.matchingNext_68

def checkExit (env : Runtime) (w : Spec.Workspace) (pending : Spec.Pending)
    (p exit : Spec.Cursor) (hdr : Header) :=
  if invalidCounter exit.body then lift env (Spec.report .terminal (env.state w pending) exit.line .syntaxError)
  else if mismatch exit.body hdr.name then lift env (Spec.report .terminal (env.state w pending) exit.line .nextWithoutFor)
  else launch env w pending p exit hdr

theorem compareName (a : HeaderAt w shadow env p hdr s i kind)
    (h : Searching w env shadow loc lines textpc%L.matchingNext_60 s m)
    (src : SourceAt w shadow r s loc lines stop) (input : Input r xs)
    (addr : bytesAt s (base env.stack.length+12) (word (positionOf stop xs)))
    (cur : Cursor stop (packed xs) s) (yes : alpha (head xs))
    (pending : Spec.Pending) (enough : cost env.stack + 87000 ≤ gas) :
    Matches (Related P) (checkExit env w pending p ⟨loc,unpack xs,lines⟩ hdr)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨n,t,ys,j,k,le,fr,next,parsed,reg,_,call⟩ :=
    Scalar.read input cur yes (dst:=textpc%L.matchingNext_64) (textstep%L.matchingNext_60 _)
  have f : Frame s (compared t .X19 (t.get .X2 <<< 0)) Scalar.regs := fr.cmp
  have cmp := steps% L.matchingNext_64 .. L.matchingNext_68 from t
  have test : name j k = hdr.name ↔ (compared t .X19 (t.get .X2 <<< 0)).equal = true := by
    have key : hdr.name = name i kind := (a.data.params p p).name
    rw [compared_eq,beq_iff_eq,reg,fr.reg _ (by decide),a.dest,BitVec.shiftLeft_zero,slotEq,key]
  have bound : size xs ≤ 1275 := Nat.le_trans (Entry.Flow.size_le (input.suffix.trans r.suffix))
    (Statement.code_bound r.origin)
  obtain ⟨q,lim,path⟩ := (Path.ofZero call).add cmp
  obtain ⟨g,rfl⟩ := splitGas gas (0+q)
  obtain ⟨u,last,eq⟩ := h.reach f (path 0) g
  rw [eq,checkExit,ite_eq_right (by rw [invalidCounter_iff input];simp [yes])]
  by_cases same : name j k = hdr.name
  · rw [ite_eq_right (by rw [test.mp same];decide)] at last
    rw [ite_eq_right (by simp [mismatch,parsed.raw,same])]
    refine beginLoop (a.keep f) last (src.keep f) input (addr.same f.mem) ?_ ?_
      (next.keep Frame.refl.cmp) pending (by omega)
    · intro x tail read
      rw [parsed.raw] at read
      cases read
      exact same
    · rw [arguments,parsed.raw]
      exact After.ofTail parsed.tail parsed.edge
  rw [ite_eq_left (by rw [Bool.eq_false_iff.mpr (mt test.mpr same)];rfl)] at last
  rw [ite_eq_left (by simp [mismatch,parsed.raw,same])]
  exact Control.Stack.nextWithoutFor.reportAt (d:=.nextWithoutFor) (env.state w pending)
    (.inl (by decide)) last.toLive last.location env.bound last.column (by unfold cost at enough;omega)

end GWBasic.Proofs.Text.Loop
