import GWBasic.Proofs.Text.Expression.Symbols.Heap.Offset

/-! Read the physical rank after a name match. Only a scalar bypasses the dimension checks. -/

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

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (contains occupied entries entry chars view)
open ImageIndex (opcode codeSize)
variable {row : Binding} {older rows : List Binding} {x y : Word} {ptr off : Nat}

variable {ctx : Context st dst ret}

variable {dims : List Nat} {ans : Option Nat}


verify_text L.compareLetter_28 .. L.compareLetter_28
verify_text L.compareLetter_36 .. L.compareLetter_48

abbrev bodyPC : Int64 := textpc%L.compareLetter_52
abbrev resolved : Int64 := textpc%L.nameResolved
abbrev invalid : Int64 := textpc%L.badSubscript

def rankSite (ix dims : List Nat) : Int64 :=
  if ix.length ≠ dims.length then invalid else if ix.length = 0 then resolved else bodyPC

theorem rankPath (rank : s.get .X0 = .ofNat 64 dims.length) (count : s.get .X7 = .ofNat 64 ix.length)
    (bounds : Indices ix) (len : dims.length ≤ 2) :
    ∃ t, Frame s t [.X19] ∧ (ix.length = dims.length → t.get .X19 = s.get .X19 + 56) ∧
      Path 4 textpc%L.compareLetter_36 s (rankSite ix dims) t := by
  have p := steps% L.compareLetter_36 .. L.compareLetter_40 from s
  have cmp : (compared s .X0 (s.get .X7 <<< (0:Nat))).equal = decide (ix.length = dims.length) := by
    rw [compared_eq,rank,count,BitVec.shiftLeft_zero]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,widthEq _ _ (by omega) (by have := bounds.1;omega),eq_comm]
  rw [cmp] at p
  by_cases same : ix.length = dims.length
  case neg =>
    rw [ite_eq_left (by simp [same])] at p
    rw [rankSite,ite_eq_left same]
    exact ⟨_,Frame.refl.cmp,fun h => False.elim (same h),p.extend (by decide)⟩
  rw [ite_eq_right (by simp [same])] at p
  have q := extendStep (extendStep p (textstep%L.compareLetter_44 _)) (textstep%L.compareLetter_48 _)
  let t := (compared s .X0 (s.get .X7 <<< (0:Nat))).put .X19 (s.get .X19 + 56)
  have f : Frame s t [.X19] := Frame.refl.cmp.put (by decide)
  refine ⟨t,f,by simp [t,get_put],?_⟩
  have zero : (t.get .X7 == 0) = decide (ix.length = 0) := by
    rw [f.reg _ (by decide),count]
    exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,decide_eq_true_eq]; exact widthEq _ 0 (by omega) (by decide))
  change Path 4 _ s (if (t.get .X7 == 0) then resolved else bodyPC) t at q
  rw [zero] at q
  simpa only [rankSite,ite_eq_right (show ¬ix.length ≠ dims.length from fun h => h same),decide_eq_true_eq] using q

theorem rank (h : Top w env shadow r loc lines last target st n xs hit s m)
    (q : Query ptr false sym ix s) (rec : Record s row older)
    (bounds : Indices ix) (addr : s.get .X27 = .ofNat 64 (start row older))
    (base : s.get .X19 = .ofNat 64 (start row older)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X0,.X19] ∧
      Top w env shadow r loc lines last target st n xs (rankSite ix row.dimensions) t u ∧
      (ix.length = row.dimensions.length → t.get .X19 = .ofNat 64 (start row older+56)) ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have lt := (region rec.fits).2
  obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.compareLetter_28 _) (gas+5)
  rw [q.mode,ite_eq_right (by decide)] at ha
  obtain ⟨b,hb,kb,eb⟩ := load8 ha addr .X0 3 (by omega) rec.rank (gas+4)
  have f : Frame s (s.put .X0 (CPU.widen row.dimensions.length.toUInt8)) [.X0] := Frame.refl.put (by decide)
  have len := rec.fields.2.2.2.1
  obtain ⟨t,ft,pos,path⟩ := rankPath (dims:=row.dimensions)
    (by rw [get_put,ite_eq_left rfl,fieldByte _ (by omega)]) (q.keep f).rank bounds len
  obtain ⟨g,u,le,hu,ku,eu⟩ := hb.walk path gas
  have fr : Frame s t [.X0,.X19] := (f.weaken (by decide)).trans (ft.weaken (by decide))
  refine ⟨g,t,u,le,fr,h.move fr hu (ka.trans (kb.trans ku)),?_,ea.trans (eb.trans eu)⟩
  intro same
  rw [pos same,f.reg _ (by decide),base,BitVec.ofNat_add]
  rfl

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
