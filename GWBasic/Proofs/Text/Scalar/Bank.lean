import GWBasic.Proofs.Text.Scalar.Name
import GWBasic.Proofs.Text.Expression.Steps
import GWBasic.Proofs.Text.Expression.Skip

/-! The scalar routine checks A through Z, consumes the letter and peeks at its immediate suffix. The selected width gives the stride in the corresponding bank. -/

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

verify_text L.scalar .. L.doubleSlot_8

private def tests : List Entry.Test.Case := [⟨.lt,65,textpc%L.syntax⟩,⟨.ge,91,textpc%L.syntax⟩]
private theorem check : Entry.Test.Checks exec .X1 textpc%L.scalar_16 textpc%L.scalar tests := by
  text_chain L.scalar to L.scalar_16

theorem validate (cur : Cursor last (packed xs) s) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.scalar s
      (if alpha (head xs) then textpc%L.scalar_16 else textpc%L.syntax) t := by
  obtain ⟨t,fr,path⟩ := Path.test check s
  have eq : ∀ b : UInt8, Entry.Test.select textpc%L.scalar_16 (CPU.widen b) tests =
      if alpha b then textpc%L.scalar_16 else textpc%L.syntax := by decide +kernel
  rw [cur.head,eq] at path
  exact ⟨t,fr,path⟩

abbrev changes : List XReg := [.X1,.X4,.X15,.X19,.X20,.X27]
abbrev regs : List XReg := .X30 :: changes

theorem index (cur : Cursor last (packed (.char (letter i.val) :: xs)) s) :
    ∃ t, Frame s t changes ∧ Cursor last (packed xs) t ∧ t.get .X19 = .ofNat 64 i.val ∧
      Path 4 textpc%L.scalar_16 s textpc%L.scalar_32 t := by
  have sub : s.get .X1 - 65 = .ofNat 64 i.val := by
    rw [cur.head]
    exact (by decide +kernel : ∀ j : Fin 26, CPU.widen (letter j.val).toNat.toUInt8 - 65 =
      .ofNat 64 j.val) i
  let a := s.put .X19 (.ofNat 64 i.val)
  have f : Frame s a [.X19] := Frame.refl.put (by decide)
  have ptr := (Control.Reference.keep (bs:=(letter i.val).toNat.toUInt8 :: packed xs) cur f).next
  have p := steps% L.scalar_16 .. L.scalar_28 from s
  simp only [get_put,ite_true,reduceCtorEq,ite_false,Entry.read_put,sub] at p
  refine ⟨Statement.fetchNext a,(f.weaken (by decide)).trans ((Statement.fetch_frame a).weaken (by decide)),
    ptr,?_,?_⟩
  · simp [Statement.fetchNext,a,get_put]
  · simpa only [Statement.fetchNext,a,get_put,reduceCtorEq,ite_false,Entry.read_put] using p

private def suffixes : List Entry.Test.Case := [⟨.eq,37,textpc%L.integerSlot⟩,⟨.eq,35,textpc%L.doubleSlot⟩]
private theorem choose : Entry.Test.Checks exec .X1 textpc%L.scalar_48 textpc%L.scalar_32 suffixes := by
  text_chain L.scalar_32 to L.scalar_48

def bank : NumericType → Int64
  | .integer => textpc%L.integerSlot
  | .single => textpc%L.scalar_48
  | .double => textpc%L.doubleSlot

theorem select (cur : Cursor last (packed xs) s) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.scalar_32 s
      (bank ((suffix (head xs)).getD .single)) t := by
  obtain ⟨t,fr,path⟩ := Path.test choose s
  have eq : ∀ b : UInt8, Entry.Test.select textpc%L.scalar_48 (CPU.widen b) suffixes =
      bank ((suffix b).getD .single) := by decide +kernel
  rw [cur.head,eq] at path
  exact ⟨t,fr,path⟩

end GWBasic.Proofs.Text.Scalar
