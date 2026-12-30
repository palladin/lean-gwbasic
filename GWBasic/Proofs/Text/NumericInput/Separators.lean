import GWBasic.Proofs.Text.NumericInput.Pair

/-! The last target requires the end of the reply. Every other target requires a comma in both buffers before advancing both pointers. -/

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Screen (Aligned)
variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value}
open Core
open Entry (Frame get_put get_compared compared compared_eq compared_ge located leading splitGas)
open Entry.Flow.Input (passId passKeep signed atomRegs fieldRegs Field Malformed noneBad)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more nextRegs)
open Kraken.AArch64 (XReg)
variable {s t u : CPU.State} {b : UInt8} {gas last n k : Nat} {pc dst next : Int64}
  {neg : Bool} {rs : List XReg} {field : Field}
open Statement (Fragment Rest)
open Expression (Input args rest PointerAt)
open Entry.Flow.Assignment (name)
open Entry.Flow renaming address → positionOf
open Spec (NumericType Request Variable)
variable {r : Fragment} {i : Fin 26} {kind : NumericType} {tail ds : Code}
  {names : List Variable} {req : Request} {stop : Nat}
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {m u' : Kraken.AArch64.MachineState} {reg : XReg}
open Entry.Flow.Input (pairRegs)
open Entry (read_put)
open Entry.Flow.Input (endRegs)

verify_text L.fieldEnd .. L.inputDone_8

private theorem targetTest (buf : Buffer last xs s) (pos : s.get .X3 = .ofNat 64 (positionOf last xs)) :
    ∃ t, Path 4 textpc%L.fieldEnd s
      (if head xs = 44 then textpc%L.fieldEnd_16 else textpc%L.lastField) t ∧ Frame s t [.X0,.X27] := by
  have eq : CPU.widen (head xs) = 44 ↔ head xs = 44 := Entry.Scan.byte_eq (b:=head xs) (v:=44)
  have fit : positionOf last xs < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) buf.fits
  have path := steps% L.fieldEnd .. L.fieldEnd_12 from s
  simp only [get_put,ite_true,read_put,pos,small_mask fit,buf.read,compared_eq,
    Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,eq,ite_not] at path
  refine ⟨_,path,?_⟩
  keep_registers

theorem lastField (buf : Buffer last xs s) (pos : s.get .X3 = .ofNat 64 (positionOf last xs))
    (h : Normalized ys) (cur : Cursor stop (packed ys) s) (edge : Rest r xs tail) :
    ∃ t, Path 6 textpc%L.fieldEnd s
      (if unpack ys = [] then textpc%L.lastField_8 else textpc%L.redoInput) t ∧ Frame s t [.X0,.X27] := by
  have ne : head xs ≠ 44 := by
    rcases edge.boundary with rfl|⟨zs,rfl⟩|⟨zs,rfl⟩ <;> exact fun e => nomatch e
  obtain ⟨a,step,fr⟩ := targetTest buf pos
  rw [ite_eq_right ne] at step
  have eq : a.get .X1 = 0 ↔ unpack ys = [] := by
    rw [fr.reg _ (by decide),cur.head]
    exact (Entry.Scan.byte_eq (b:=head ys) (v:=0)).trans
      ((h.tokens.symbol 0).symm.trans (Entry.Flow.head_zero h.tokens.ascii))
  have path := steps% L.lastField .. L.lastField_4 from a
  simp only [compared_eq,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,eq,ite_not] at path
  exact ⟨_,step.add path,fr.cmp⟩

theorem commaTest (buf : Buffer last (.char ','::xs) s)
    (pos : s.get .X3 = .ofNat 64 (positionOf last (.char ','::xs))) (cur : Cursor stop (packed ys) s) :
    ∃ t, Path 6 textpc%L.fieldEnd s
      (if head ys = 44 then textpc%L.fieldEnd_24 else textpc%L.redoInput) t ∧ Frame s t [.X0,.X27] := by
  obtain ⟨a,step,fr⟩ := targetTest buf pos
  rw [Entry.Flow.head_cons,ite_eq_left (by decide)] at step
  have eq : a.get .X1 = 44 ↔ head ys = 44 := by
    rw [fr.reg _ (by decide),cur.head]
    exact Entry.Scan.byte_eq (b:=head ys) (v:=44)
  have path := steps% L.fieldEnd_16 .. L.fieldEnd_20 from a
  simp only [compared_eq,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,eq,ite_not] at path
  exact ⟨_,step.add path,fr.cmp⟩

theorem commas (buf : Buffer last (.char ',' :: xs) s)
    (pos : s.get .X3 = .ofNat 64 (positionOf last (.char ',' :: xs)))
    (h : Normalized (.char ','::ys)) (cur : Cursor stop (packed (.char ','::ys)) s) (hi : 63240 ≤ stop) :
    ∃ t, Path 9 textpc%L.fieldEnd s textpc%L.inputField t ∧ Frame s t endRegs ∧ PairAt last stop xs ys t := by
  obtain ⟨a,step,fr⟩ := commaTest buf pos cur
  rw [Entry.Flow.head_cons,ite_eq_left (by decide)] at step
  obtain ⟨targets,advance⟩ := buf.drop
  obtain ⟨data,addr⟩ := (h.buffer cur hi).drop
  have path := steps% L.fieldEnd_24 .. L.fieldEnd_32 from a
  simp only [get_put,reduceCtorEq,ite_false] at path
  have f : Frame s ((a.put .X3 (a.get .X3+1)).put .X4 (a.get .X4+1)) endRegs :=
    ((fr.weaken (by decide)).put (by decide)).put (by decide)
  refine ⟨_,step.add path,f,targets.same f.mem,?_,data.same f.mem,?_,hi,h.punct (by decide)⟩
  · rw [get_put,ite_eq_right (by decide),get_put,ite_eq_left rfl,
      fr.reg _ (by decide),pos,←advance,BitVec.ofNat_add];rfl
  · rw [get_put,ite_eq_left rfl,fr.reg _ (by decide),cur.ptr,←addr,BitVec.ofNat_add];rfl

end GWBasic.Proofs.Text.NumericInput
