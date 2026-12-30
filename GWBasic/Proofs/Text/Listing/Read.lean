import GWBasic.Proofs.Text.Listing.References

/-! The two line-reference forms consume the dot or the decimal
number, followed by blanks. The endpoints survive either path. -/

namespace GWBasic.Proofs.Text.Control.Path

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas SpaceLoop leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}


open Interactive.Entry.Flow (split_cons split_spaces not_dot reference_none)
open Spec.Parser (lineRef)

theorem symbol {b : UInt8} (a : Tokens xs) (value : head xs = b)
    (low : 32 ≤ b.toNat := by decide) (hi : b.toNat ≤ 126 := by decide) :
    ∃ ys, xs = .char (Char.ofNat b.toNat) :: ys := by
  subst b
  cases xs with
  | nil => contradiction
  | cons t xs =>
    rw [Interactive.Entry.Flow.head_cons] at low hi ⊢
    cases t with
    | char c => exact ⟨xs,by rw [show Char.ofNat (Interactive.Entry.Store.tag (.char c)).toNat = c from
                                  Statement.char_code a.ok]⟩
    | keyword k =>
      have test : ∀ k, 126 < (Interactive.Entry.Store.tag (.keyword k)).toNat := by intro k;cases k <;> decide +kernel
      exact False.elim (Nat.not_lt.mpr hi (test k))
    | numeric v => cases v <;> simp [Interactive.Entry.Store.tag,tokenBytes,Spec.Value.kind] at low
    | _ => contradiction

theorem RefCode.run {bad dot read : Int64} (code : RefCode pc bad dst dot read)
    (a : Tokens xs) (h : Active w env shadow loc lines pc s m)
    (cur : Cursor stop (packed xs) s) (budget : need+852000 ≤ gas) :
    ∃ g t u next, need ≤ g ∧ Active w env shadow loc lines next t u ∧
      (∀ r ∈ [XReg.X7,.X8], t.get r = s.get r) ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) ∧
      ((lineRef (splitArgs (unpack xs)).1 = none ∧ next = bad) ∨
      ∃ ref ys, lineRef (splitArgs (unpack xs)).1 = some (ref,(splitArgs (unpack ys)).1) ∧
        w.resolve ref ≤ 65529 ∧ t.get .X17 = .ofNat 64 (w.resolve ref) ∧
        Cursor stop (packed ys) t ∧ Tokens ys ∧ next = dst) := by
  obtain ⟨g,b,v,lo,fr,atArg,live,step⟩ := Path.test code.test h cur
    (gas := gas) (need := need+851994) (by simp [refTests];omega)
  rw [ref_select] at live
  by_cases point : head xs = 46
  · rw [ite_eq_left point] at live
    obtain ⟨ys,eq⟩ := symbol a point
    subst xs
    obtain ⟨j,rfl⟩ := splitGas g 1
    let x := b.put .X17 (b.get .X9)
    have init : Frame b x [.X17] := Frame.refl.put (by decide)
    obtain ⟨y,ready,mid⟩ := reach live init (code.current 0 b) j
    have ptr : Cursor stop (46 :: packed ys) x := Reference.keep atArg init
    obtain ⟨k,t,u,left,keep,after,last,path⟩ :=
      spaced code.skip a.tail ready ptr (gas := j) (need := need) (by omega)
    refine ⟨k,t,u,dst,left,last,?_,step.trans (mid.trans path),.inr ⟨.current,spaces ys,?_,?_,?_,
      after,a.tail.rest,rfl⟩⟩
    · intro r hr
      have ne : r ∉ Changes ∧ r ∉ [XReg.X17] := by revert r;decide
      rw [keep.reg _ ne.1,init.reg _ ne.2,fr.reg _ (by simp)]
    · change lineRef (splitArgs (.char '.' :: unpack ys)).1 = _
      rw [split_cons _ (by decide) (by decide) (by decide),← a.tail.source,split_spaces];rfl
    · change w.current ≤ 65529
      rw [h.saved.table.current]
      exact h.saved.table.valid.current
    · rw [keep.reg _ (by decide)]
      simp [x,get_put,live.stored.current,Spec.Workspace.resolve,live.saved.table.current]
  have no : ¬begins (.char '.') (splitArgs (unpack xs)).1 := mt (a.begins 46).mpr point
  rw [ite_eq_right point] at live
  by_cases d : digit (head xs)
  · rw [ite_eq_left d] at live
    have le : size xs ≤ stop := cur.size
    have fits := cur.fits
    obtain ⟨j,t,u,ys,n,left,frame,after,small,num,⟨tail,parsed,rest⟩,suf,atEnd,path⟩ :=
      Reference.call live.toLive a atArg d (code.bl _) (by omega : need+1+5+13*size xs ≤ g)
        code.ordinary code.cut
    obtain ⟨k,rfl⟩ := splitGas j 1
    have same : Frame t t [] := Frame.refl
    obtain ⟨z,last,done⟩ := reach (live.keep frame atEnd) same (code.finish 0 t) k
    refine ⟨k,t,z,dst,by omega,last,?_,step.trans (path.trans done),
      .inr ⟨.number n,ys,?_,small,num,after,a.sub suf.suffix.subset,rfl⟩⟩
    · intro r hr
      have ne : r ∉ Reference.callRegs := by revert r;decide
      exact (frame.reg r ne).trans (fr.reg r (by simp))
    · rw [not_dot no,parsed,Option.map_some,←rest]
  · rw [ite_eq_right d] at live
    refine ⟨g,b,v,bad,by omega,live,fun q _ => fr.reg _ (by simp),step,.inl ⟨?_,rfl⟩⟩
    rw [not_dot no,reference_none a.ascii (mt a.digit_iff.mp d)]
    rfl

end GWBasic.Proofs.Text.Control.Path
