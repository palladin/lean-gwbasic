import GWBasic.Proofs.Text.Scalar.Layout

/-! Bound a scalar read by the bytes it actually consumes, so repeated targets in a single INPUT statement share the same instruction budget. -/

namespace GWBasic.Proofs.Text.Scalar

open Core AArch64 Interactive
open Control (Active Live Tokens Tail SourceAt)
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas leading)
open Interactive.Entry.Flow (packed head size splitArgs space_free)
open Interactive.Entry.Flow.Assignment (name)
open Kraken.AArch64 (MachineState XReg)
open Spec (Code Token spaces NumericType)
open Statement (Fragment Cursor)
open Expression (Input args rest Consumed)
open Defaults (alpha letter)
open Screen (Edge)
variable {xs ys zs : Code} {r : Fragment} {i : Fin 26} {kind : NumericType} {b : UInt8}
open Expression (Path PointerAt extendStep)
open Control.Path (exec more)
variable {s t : CPU.State} {pc dst : Int64} {gas last : Nat} {bs : List UInt8}
open Entry.Flow.Expression.Scalar (suffix)
open Entry.Packed (width)

theorem following (tokens : Tokens xs) (cur : Cursor last (packed xs) s) :
    ∃ k t, k + 5*size (spaces (after xs)) ≤ 6 + 5*size xs ∧
      Frame s t Statement.Changes ∧ Cursor last (packed (spaces (after xs))) t ∧
      exec k (if (suffix (head xs)).isSome then textpc%L.nextChar else textpc%L.skipSpace) s =
        exec 0 (CPU.returnPC s .X30) t := by
  by_cases explicit : (suffix (head xs)).isSome
  · have cases' : ∀ b : UInt8, (suffix b).isSome → b = 37 ∨ b = 35 ∨ b = 33 := by decide +kernel
    obtain ⟨ys,e⟩ := Control.Path.symbol tokens (b:=head xs) rfl
      (by rcases cases' _ explicit with h|h|h <;> rw [h] <;> decide)
      (by rcases cases' _ explicit with h|h|h <;> rw [h] <;> decide)
    rw [after,ite_eq_left explicit,ite_eq_left explicit]
    generalize head xs = b at e
    subst xs
    obtain ⟨t,fr,ptr,run⟩ := Control.Path.nextChar
      (b:=(Char.ofNat b.toNat).toNat.toUInt8) (bs:=packed ys) cur 0
    rw [tokens.tail.bytes] at ptr
    refine ⟨_,t,?_,fr,ptr,run⟩
    change 0+5+leading (packed ys)*5+1+5*size (spaces ys) ≤ 6+5*(size ys+1)
    have := tokens.tail.length
    omega
  · have ptr : PointerAt last (packed xs) s := ⟨cur.fits,cur.size,cur.data,cur.ptr⟩
    obtain ⟨t,fr,atNext,run⟩ := ptr.skip 0
    rw [after,ite_eq_right explicit,ite_eq_right explicit]
    rw [tokens.bytes] at atNext
    exact ⟨_,t,by have := tokens.length;omega,fr,atNext,run⟩

theorem read (input : Input r xs) (cur : Cursor last (packed xs) s) (yes : alpha (head xs))
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.scalar
      (s.put .X30 dst.toUInt64.toBitVec))) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ n t ys i kind, n + 5*size ys ≤ 25 + 5*size xs ∧
      Frame s t regs ∧ Cursor last (packed ys) t ∧ Parsed r xs ys i kind ∧
      t.get .X19 = .ofNat 64 (slot i kind) ∧ t.get .X15 = width kind ∧
      exec n pc s = exec 0 dst t := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  have fa : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨b,fb,check⟩ := validate (Control.Reference.keep cur fa)
  rw [ite_eq_left yes] at check
  obtain ⟨i,ys,rfl,parsed⟩ := parse input yes
  obtain ⟨c,fc,cc,ix,step⟩ := index (((Control.Reference.keep cur fa).keep fb))
  obtain ⟨d,fd,w,p,last'⟩ := layout ix cc
  have fr : Frame a d changes := ((fb.weaken (by decide)).trans fc).trans (fd.weaken (by decide))
  obtain ⟨k,t,le,ft,ptr,run⟩ := following input.toTail.toTokens.tail (Control.Reference.keep cc fd)
  rw [fr.ret] at run
  have lr : CPU.returnPC a .X30 = dst := by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]
  rw [lr] at run
  obtain ⟨j,bound,path⟩ := (((Path.step bl plain).add check).add step).add last'
  refine ⟨k+j,t,_,i,_,?_,((fa.weaken (by decide)).trans (fr.weaken (by decide))).trans (ft.weaken (by decide)),ptr,parsed,
    (ft.reg _ (by decide)).trans p,(ft.reg _ (by decide)).trans w,(path k).trans run⟩
  change _ ≤ 25 + 5*(size ys+1)
  omega

theorem reject (cur : Cursor last (packed xs) s) (bad : ¬ alpha (head xs))
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.scalar
      (s.put .X30 dst.toUInt64.toBitVec))) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t, Frame s t regs ∧ Path 5 pc s textpc%L.syntax t := by
  have fa : Frame s (s.put .X30 dst.toUInt64.toBitVec) [.X30] := Frame.refl.put (by decide)
  obtain ⟨b,fb,check⟩ := validate (Control.Reference.keep cur fa)
  rw [ite_eq_right bad] at check
  exact ⟨b,(fa.weaken (by decide)).trans (fb.weaken (by decide)),(Path.step bl plain).add check⟩

end GWBasic.Proofs.Text.Scalar
