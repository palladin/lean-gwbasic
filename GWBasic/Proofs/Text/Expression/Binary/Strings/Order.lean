import GWBasic.Proofs.Text.Expression.Binary.Strings.Fetch

/-! Compare unsigned bytes. For equal characters Kraken continues at the length tests. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Strings

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared byte_widen)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code)
open Spec.Expression (Infix)
open Spec.Session (perform)
open High (Mapped HasByte writeByte)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {p q : Word} {b : UInt8} {x y : String} {op : Infix}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}

variable {cs ds : List Char} {c f : Char} {o : Ordering}


verify_text L.compareBytes_28 .. L.compareBytes_40

def nextPC : Ordering → Int64
  | .lt => decision .lt
  | .eq => textpc%L.compareBytes
  | .gt => decision .gt

theorem byteOrder (left : s.get .X0 = .ofNat 64 c.toNat) (right : s.get .X16 = .ofNat 64 f.toNat)
    (lc : c.toNat ≤ 255) (lf : f.toNat ≤ 255) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.compareBytes_28 s (nextPC (compare c f)) t := by
  let t := compared s .X0 (s.get .X16)
  have first := Path.step (textstep%L.compareBytes_28 s)
  simp only [BitVec.shiftLeft_zero] at first
  have two := first.add (Path.step (textstep%L.compareBytes_32 t))
  have less : (!t.ge) = true ↔ c.toNat < f.toNat := by
    simp only [t,compared_ge,Bool.not_eq_true',decide_eq_false_iff_not,
      left,right,BitVec.le_def,BitVec.toNat_ofNat]
    omega
  rw [cmp]
  refine ⟨t,Frame.refl.cmp,?_⟩
  split
  · rename_i lt
    rw [ite_eq_left (less.mpr lt)] at two
    exact two.extend (by decide)
  rename_i ge
  rw [ite_eq_right (mt less.mp ge)] at two
  have three := two.add (Path.step (textstep%L.compareBytes_36 t))
  have ne : (!t.equal) = true ↔ c.toNat ≠ f.toNat := by
    simp only [t,compared_eq,Bool.not_eq_true',beq_eq_false_iff_ne,
      left,right,ne_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat]
    omega
  split
  · rename_i eq
    rw [ite_eq_right (mt ne.mp (fun no => no eq))] at three
    exact three.add (Path.step (textstep%L.compareBytes_40 t))
  · rename_i diff
    rw [ite_eq_left (ne.mpr diff)] at three
    exact three.extend (by decide)

theorem onePair (h : At n textpc%L.compareBytes_16 s m)
    (scan : Scan s m.data p q i (c::cs) (f::ds)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t fetched ∧ At n (nextPC (compare c f)) t u ∧
      Scan t u.data p q (i+1) cs ds ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨j,b,fj,hb,k,l,r,kb,x⟩ := fetch h scan (gas+4)
  obtain ⟨t,ft,path⟩ := byteOrder l r (scan.left.bytes c List.mem_cons_self)
    (scan.right.bytes f List.mem_cons_self)
  obtain ⟨g,u,le,last,ku,y⟩ := hb.walk path gas
  exact ⟨g,t,u,le,fj.trans (ft.weaken (by decide)),last,k.keep ft ku,kb.trans ku,x.trans y⟩

end GWBasic.Proofs.Text.Expression.Binary.Strings
