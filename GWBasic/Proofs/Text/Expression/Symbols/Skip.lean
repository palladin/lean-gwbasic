import GWBasic.Proofs.Text.Expression.Symbols.Letters
import GWBasic.Proofs.Text.Expression.Steps

/-! A letter occupies one byte. Check the packed-literal tests before reading its successor. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}


verify_text L.skipToken .. L.readToken_8
verify_text L.nextLetter .. L.nextLetter_32

theorem skip (cur : Cursor last (b::bs) s) (word : letterByte b) :
    ∃ t, Frame s t nextRegs ∧ Cursor last bs t ∧
      Path 11 textpc%L.nextLetter s textpc%L.nextLetter_4 t := by
  let a := s.put .X30 (textpc%L.nextLetter_4).toUInt64.toBitVec
  have fa : Frame s a [.X30] := Frame.refl.put (by decide)
  have test : CPU.widen b ≠ 28 ∧ CPU.widen b ≠ 29 ∧ CPU.widen b ≠ 31 := by
    exact (by decide +kernel : ∀ b : UInt8, letterByte b → CPU.widen b ≠ 28 ∧
      CPU.widen b ≠ 29 ∧ CPU.widen b ≠ 31) b word
  have x : a.get .X1 = CPU.widen b := (fa.reg _ (by decide)).trans cur.head
  have q := steps% L.skipToken .. L.skipToken_8 from a
  rw [ite_eq_left (by simp [compared_eq,get_put,x];exact test.1)] at q
  have y := extendStep (extendStep q (textstep%L.skipTokenSingle _)) (textstep%L.skipTokenSingle_4 _)
  rw [ite_eq_left (by simp [compared_eq,get_compared,get_put,x];exact test.2.1)] at y
  have z := extendStep (extendStep y (textstep%L.skipTokenDouble _)) (textstep%L.skipTokenDouble_4 _)
  rw [ite_eq_left (by simp [compared_eq,get_compared,get_put,x];exact test.2.2)] at z
  have last' := extendStep (extendStep (extendStep z (textstep%L.readToken _))
    (textstep%L.readToken_4 _)) (textstep%L.readToken_8 _)
  have ptr := (Control.Reference.keep cur fa).next
  let z := compared (compared (compared (a.put .X4 (a.get .X4 + 1)) .X1 28) .X1 29) .X1 31
  let p := mask (a.get .X4 + 1)
  let t := (z.put .X27 p).put .X1 (CPU.widen (z.read p))
  have ft : Frame s t nextRegs := by unfold t z a;keep_registers
  refine ⟨t,ft,⟨ptr.fits,ptr.size,ptr.data.same rfl,?_,?_⟩,?_⟩
  · have := ptr.ptr
    simpa only [t,z,get_compared,Statement.fetchNext,get_put,ite_true,reduceCtorEq,ite_false] using this
  · have := ptr.head
    simpa only [t,p,z,Entry.read_compared,read_put,Statement.fetchNext,get_put,ite_true] using this
  simp only [CPU.returnPC,get_put,get_compared,read_put,ite_true,reduceCtorEq,ite_false] at last'
  have lr : a.get .X30 = (textpc%L.nextLetter_4).toUInt64.toBitVec := by unfold a;rw [get_put,ite_eq_left rfl]
  rw [lr] at last'
  exact (Path.step (textstep%L.nextLetter s)).add last'

end GWBasic.Proofs.Text.Expression.Symbols
