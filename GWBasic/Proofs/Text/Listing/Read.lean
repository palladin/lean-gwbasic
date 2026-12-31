import GWBasic.Proofs.Text.Control.Path

namespace GWBasic.Proofs.Text.Control.Path

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas SpaceLoop)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace}

/-! The three copies of the reference parser in LIST and EDIT. -/

section
variable {s : CPU.State} {gas : Nat} {pc dst : Int64}

def refTests (dot bad : Int64) : List Interactive.Entry.Test.Case := [⟨.eq, 46, dot⟩, ⟨.lt, 48, bad⟩, ⟨.ge, 58, bad⟩]

theorem ref_select (dot bad read : Int64) (b : UInt8) :
    Interactive.Entry.Test.select read (CPU.widen b) (refTests dot bad) =
    if b = 46 then dot else if digit b then read else bad := by
  have isDot : (CPU.widen b == 46) = true ↔ b = 46 := by
    rw [beq_iff_eq]; exact Interactive.Entry.Scan.byte_eq (v := 46)
  have d : ∀ b : UInt8, digit b ↔ (48 ≤ CPU.widen b ∧ ¬58 ≤ CPU.widen b) := by decide +kernel
  simp only [Interactive.Entry.Test.select, Interactive.Entry.Test.Case.holds, refTests, isDot, d]
  simp [BitVec.le_def]
  split
  · rfl
  · split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

structure RefCode (pc bad dst : Int64) (dot read : Int64) : Prop where
  test : Interactive.Entry.Test.Checks exec .X1 read pc (refTests dot bad)
  current : ∀ g s, exec (g+1) dot s = exec g (dot+4) (s.put .X17 (s.get .X9))
  skip : Drop region (dot+4) dst
  bl : ∀ s, Block.atInstruction read s = .ok (.internal,located textpc%L.readLineNumber
    (s.put .X30 (read+4).toUInt64.toBitVec))
  ordinary : read ≠ ImageIndex.pollPC
  cut : Reference.region.cut (read+4) = true
  finish : ∀ g s, exec (g+1) (read+4) s = exec g dst s

verify_text L.editArgument_24 .. L.editCurrentSpace_20

theorem editRef : RefCode textpc%L.editArgument_24 textpc%L.illegal textpc%L.editSuffix textpc%L.editCurrent textpc%L.editArgument_48 := by
  refine ⟨?_,fun _ s => more (textstep%L.editCurrent s),?_,textstep%L.editArgument_48,
    by decide +kernel,by decide +kernel,fun _ s => more (textstep%L.editArgument_52 s)⟩
  · text_chain L.editArgument_24 to L.editArgument_48
  · constructor
    · intro gas s;exact more (textstep%L.editCurrent_4 s)
    · change SpaceLoop exec textpc%L.editCurrentSpace textpc%L.editSuffix
      space_steps more (textstep%L.editCurrentSpace) (textstep%L.editCurrentSpace_4)
        (textstep%L.editCurrentSpace_8) (textstep%L.editCurrentSpace_12)
        (textstep%L.editCurrentSpace_16) (textstep%L.editCurrentSpace_20)

verify_text L.listArgument_40 .. L.listCurrentSpace_20

theorem firstRef : RefCode textpc%L.listArgument_40 textpc%L.syntax textpc%L.listFirst textpc%L.listCurrent textpc%L.listArgument_64 := by
  refine ⟨?_,fun _ s => more (textstep%L.listCurrent s),?_,textstep%L.listArgument_64,
    by decide +kernel,by decide +kernel,fun _ s => more (textstep%L.listArgument_68 s)⟩
  · text_chain L.listArgument_40 to L.listArgument_64
  · constructor
    · intro gas s;exact more (textstep%L.listCurrent_4 s)
    · change SpaceLoop exec textpc%L.listCurrentSpace textpc%L.listFirst
      space_steps more (textstep%L.listCurrentSpace) (textstep%L.listCurrentSpace_4)
        (textstep%L.listCurrentSpace_8) (textstep%L.listCurrentSpace_12)
        (textstep%L.listCurrentSpace_16) (textstep%L.listCurrentSpace_20)

verify_text L.rangeArgument_24 .. L.rangeCurrentSpace_20

theorem lastRef : RefCode textpc%L.rangeArgument_24 textpc%L.syntax textpc%L.rangeLast textpc%L.rangeCurrent textpc%L.rangeArgument_48 := by
  refine ⟨?_,fun _ s => more (textstep%L.rangeCurrent s),?_,textstep%L.rangeArgument_48,
    by decide +kernel,by decide +kernel,fun _ s => more (textstep%L.rangeArgument_52 s)⟩
  · text_chain L.rangeArgument_24 to L.rangeArgument_48
  · constructor
    · intro gas s;exact more (textstep%L.rangeCurrent_4 s)
    · change SpaceLoop exec textpc%L.rangeCurrentSpace textpc%L.rangeLast
      space_steps more (textstep%L.rangeCurrentSpace) (textstep%L.rangeCurrentSpace_4)
        (textstep%L.rangeCurrentSpace_8) (textstep%L.rangeCurrentSpace_12)
        (textstep%L.rangeCurrentSpace_16) (textstep%L.rangeCurrentSpace_20)

end

/-! The two line-reference forms consume the dot or the decimal
number, followed by blanks. The endpoints survive either path. -/

open Interactive.Entry.Flow (split_cons split_spaces not_dot reference_none)
open Spec.Parser (lineRef)

variable {env : Runtime} {s t : CPU.State} {m u : MachineState} {loc : Option Nat}
  {lines : List Spec.Line} {gas stop need : Nat} {xs ys : Code} {pc dst : Int64}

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
