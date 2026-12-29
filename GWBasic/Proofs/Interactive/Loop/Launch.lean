import GWBasic.Proofs.Interactive.Loop.Locate
import GWBasic.Proofs.Interactive.Loop.Initialize

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Spec (Code NumericType Header)
open Packed Arithmetic
open Assignment (name)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop : Nat} {xs : Code}
  {j : Fin 26} {kind : NumericType} {hdr : Header} {loc : Option Nat} {exit : Spec.Cursor}

verify_pc L.unmatchedFor .. L.unmatchedFor_4

/-- After a successful header, FOR either diagnoses the original
source line or continues at the matching NEXT to initialize its frame. -/
def launch (p : Spec.Cursor) (s : Spec.State) (hdr : Header) :=
  match Spec.findNext p with
  | none => Spec.report .terminal s p.line .forWithoutNext
  | some exit =>
    if mismatch exit.body hdr.name then Spec.report .terminal s exit.line .nextWithoutFor
    else enter s (counter hdr p exit) hdr.start

private theorem found (a : Prepared s p hdr m j kind)
    (h : Status s exit stop m 1) (cur : Cursor stop exit.body m)
    (lo : 1470000 ≤ gas) :
    Sim (if mismatch exit.body hdr.name then Spec.report .terminal s exit.line .nextWithoutFor
      else enter s (counter hdr p exit) hdr.start) (exec gas pc%L.matchingNext_4 m) := by
  obtain ⟨k,rfl⟩ := splitGas gas 8
  obtain ⟨u,first,au,hu,cu,addr⟩ := prepareExit a h cur k
  obtain ⟨g,t,left,run,ft,ct,src⟩ := matching.run cu h.source au.dest
    (by omega : 1450200+13801 ≤ k)
  have eq : hdr.name = name j kind := (au.data.params p exit).name
  rw [first,run,← eq]
  cases bad : mismatch exit.body hdr.name with
  | true =>
    simp only [ite_true]
    exact report (d := .nextWithoutFor) (hu.keep ft).active (.inl (by decide)) (by omega)
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have active := commit au hu cu.toBuffer addr bad
    exact initCounter (au.keep ft) (active.keep ft) ct src left

private theorem missing (a : Prepared s p hdr m j kind) (act : Active s loc m 1)
    (lo : 1470000 ≤ gas) :
    Sim (Spec.report .terminal s p.line .forWithoutNext) (exec gas pc%L.unmatchedFor m) := by
  obtain ⟨j,rfl⟩ := splitGas gas 1
  have fit := room a.room
  obtain ⟨g,t,stop,ys,left,step,h,_⟩ := Stack.restore act a.saved a.ptr (by omega)
    pc%L.unmatchedFor_4 (by omega : 212+29 ≤ j)
  change exec _ _ (m.put .X30 pc%L.unmatchedFor_4) = _ at step
  obtain ⟨k,rfl⟩ := splitGas g 1
  rw [more (step%L.unmatchedFor _),step,more (step%L.unmatchedFor_4 _)]
  exact report (d := .forWithoutNext) h (.inl (by decide)) (by omega)

def reserve (p : Spec.Cursor) := 1470000 + Search.allowance p

theorem findNext (a : Prepared s p hdr m j kind) (h : Status s p stop m 1)
    (cur : Cursor stop xs m) (src : Reach xs) (edge : Boundary xs p.body)
    (depth : m.get .X6 = 0) (list : m.get .X5 = 0) (lo : reserve p ≤ gas) :
    Sim (launch p s hdr) (exec gas pc%L.findNext m) := by
  obtain ⟨g,t,left,run,ft,done⟩ := Search.locate h cur edge src depth list lo
  rw [launch,run]
  cases eq : Spec.findNext p with
  | none =>
    rw [eq] at done
    obtain ⟨loc,act⟩ := done
    exact missing (a.keep ft) act left
  | some exit =>
    rw [eq] at done
    obtain ⟨stop,ht,ct⟩ := done
    exact found (a.keep ft) ht ct left

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
