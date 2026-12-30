import GWBasic.Proofs.Text.Loop.Records
import GWBasic.Proofs.Text.Expression.Skip

/-! Read the next stored line number, clear the NEXT-list flag and skip leading spaces. -/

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
open Control.Stack (Loose Plain alignedShape)
open Screen (Aligned)
open Spec (scanNext findNext)
open Entry.Flow (space_free)
variable {x : Token} {list : Bool} {depth : Nat}
open Entry.Flow.Loop.Search (stopList flag)
open Entry.Store.Extended (tag tag_ok)
open Control (Position)
open Entry.Store.Extended (records record_length)
variable {pre post : List Row} {line : Row}
open Entry (read_put leading)
open Expression (PointerAt)


theorem openRow (row : Control.RecordAt pre line s)
    (pos : s.get .X10 = .ofNat 64 (Control.address pre)) :
    ∃ t, Path 7 textpc%L.scanLoopLine_20 s textpc%L.scanLoopLine_48 t ∧
      Frame s t [.X12,.X4,.X27,.X0,.X5] ∧ t.get .X12 = .ofNat 64 line.number ∧
      t.get .X4 = .ofNat 64 (Control.address pre+1) ∧ t.get .X5 = flag false := by
  have fit := row.fits
  have small := row.small
  have buf := row.bytes
  rw [record,List.append_assoc,bytesAt.append] at buf
  rw [record_length] at fit
  have data : bytesAt s (Control.address pre) [line.number.toUInt8, (line.number >>> 8).toUInt8] := buf.1
  obtain ⟨lo,tail⟩ := bytesAt.cons.mp data
  have high := (bytesAt.cons.mp tail).1
  have next : BitVec.ofNat 64 (Control.address pre) + 1 = .ofNat 64 (Control.address pre + 1) := by
    rw [BitVec.ofNat_add (Control.address pre) 1];rfl
  have path := steps% L.scanLoopLine_20 .. L.scanLoopLine_44 from s
  refine ⟨_,path,?_,?_,?_,?_⟩
  · keep_registers
  all_goals simp only [get_put,read_put,ite_true,reduceCtorEq,ite_false,pos,
    small_mask (by omega : Control.address pre < 65536),lo,next,
    small_mask (by omega : Control.address pre + 1 < 65536),high,
    Entry.Store.header (by omega : line.number ≤ 65535)]
  rfl

theorem firstToken (row : Control.RecordAt pre line s)
    (ptr : s.get .X4 = .ofNat 64 (Control.address pre+1)) :
    ∃ t, Path (8+5*leading (packed line.encoded.body)) textpc%L.scanLoopLine_48 s textpc%L.findNext t ∧
      Frame s t Control.Path.nextRegs ∧ Cursor (Control.stop pre line) (packed (spaces line.encoded.body)) t := by
  let a := s.put .X30 (textpc%L.scanLoopLine_52).toUInt64.toBitVec
  let b := a.put .X4 (a.get .X4+1)
  have f : Frame s b Control.Path.nextRegs := (Frame.refl.put (by decide)).put (by decide)
  have fit := row.fits
  rw [record_length] at fit
  have data := row.bytes
  rw [record,List.append_assoc,bytesAt.append] at data
  have cur : PointerAt (Control.stop pre line) (packed line.encoded.body) b := by
    change PointerAt (Control.address pre+2+size line.encoded.body) _ _
    change Control.address pre + (3+size line.encoded.body) ≤ 61324 at fit
    refine ⟨by omega,Nat.le_add_left _ _,?_,?_⟩
    · rw [show (packed line.encoded.body).length = size line.encoded.body from rfl,Nat.add_sub_cancel]
      exact data.2.same f.mem
    rw [show (packed line.encoded.body).length = size line.encoded.body from rfl,Nat.add_sub_cancel]
    simp only [b,a,get_put,ite_true,reduceCtorEq,ite_false,ptr,BitVec.ofNat_add]
    simp [BitVec.add_assoc]
  obtain ⟨t,ft,look,path⟩ := cur.skip 0
  rw [show CPU.returnPC b .X30 = textpc%L.scanLoopLine_52 by simp [CPU.returnPC,b,a,get_put];rfl] at path
  rw [(Loop.row line).bytes] at look
  have start := (Path.step (textstep%L.scanLoopLine_48 s)).add (Path.step (textstep%Control.Path.L.nextChar a))
  have run := extendStep (start.add (.ofZero path)) (textstep%L.scanLoopLine_52 _)
  exact ⟨t,run.extend (by omega),f.trans (ft.weaken (by decide)),look⟩

end GWBasic.Proofs.Text.Loop
