import GWBasic.Proofs.Text.Expression.Skip
import GWBasic.Proofs.Text.Expression.Entry
import GWBasic.Proofs.Text.ReadNumber

/-! Read a packed literal. Its payload can contain any byte, so the
cursor moves by its encoded width before looking for the next token. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}

namespace Number

open Interactive.Entry.Store (Text)
open Spec (NumericType Value)
open Interactive.Entry (leading afterSpaces)
open Control.Reference (keep)
open Temps (At Count Kept Init)

variable {v : Value}

open Interactive.Entry.Packed (width loadRegs)
open Interactive.Entry.Packed renaming bytes → byteCount
open Interactive.Entry.Flow (size_cons head_cons)
open Interactive.Entry.Flow renaming address → positionOf
open Interactive.Entry.Store (tag)
open Interactive.Entry.Scan.Extended (exec more region)
open Statement (Changes)
open Control.Path (nextRegs)


abbrev numberRegs : List XReg := [.X15,.X1,.X4,.X27,.X30] ++ loadRegs

theorem payload (cur : Cursor last (packed (.numeric v :: xs)) s) :
    let i := positionOf last (.numeric v :: xs)+1
    i+byteCount v.kind = positionOf last xs ∧ i+byteCount v.kind ≤ 65536 ∧
      bytesAt s i (valueBytes v) ∧ bytesAt s (positionOf last xs) (packed xs ++ [0]) ∧ size xs ≤ last := by
  have eq : tokenBytes (.numeric v) = tag (.numeric v) :: valueBytes v := by cases v <;>rfl
  have le : size (.numeric v :: xs) ≤ last := cur.size
  rw [size_cons,eq,List.length_cons,Interactive.Entry.Packed.size] at le
  have step : positionOf last (.numeric v :: xs)+1+byteCount v.kind = positionOf last xs := by
    unfold positionOf
    rw [size_cons,eq,List.length_cons,Interactive.Entry.Packed.size];omega
  have b : bytesAt s (positionOf last (.numeric v :: xs)) (packed (.numeric v :: xs) ++ [0]) := cur.data
  rw [packed,List.flatMap_cons,eq,List.cons_append,List.cons_append,List.append_assoc,
    bytesAt.cons,bytesAt.append,Interactive.Entry.Packed.size,step] at b
  exact ⟨step,by rw [step];exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt cur.fits),b.2.1,b.2.2,by omega⟩

private theorem check : SpaceSteps exec := by space_checks more

verify_text L.singleToken .. L.loadNumber_16

theorem load (cur : Cursor last (packed (.numeric v :: xs)) s)
    (valid : Tokens xs) (fmt : s.get .X15 = width v.kind)
    (lo : need+69+leading (packed xs)*5 ≤ gas) :
    ∃ g t, need ≤ g ∧ exec gas textpc%L.loadNumber s = exec g textpc%L.atomEnd t ∧
      Frame s t numberRegs ∧ Cursor last (packed (spaces xs)) t ∧ Holds t v := by
  obtain ⟨step,fits,buf,after,size⟩ := payload cur
  obtain ⟨j,rfl⟩ : ∃ j, gas = j+59+2 := ⟨gas-61,by omega⟩
  let a := s.put .X19 (s.get .X4+1)
  have fa : Frame s a [.X19] := Frame.refl.put (by decide)
  have pos : a.get .X19 = .ofNat 64 (positionOf last (.numeric v :: xs)+1) := by
    unfold a
    rw [get_put,ite_eq_left rfl,cur.ptr,BitVec.ofNat_add];rfl
  obtain ⟨g,b,low,call,fb,ptr,held⟩ :=
    Interactive.Entry.Scan.Extended.Packed.readNumber j textpc%L.loadNumber_8 fits
      ((fa.reg _ (by decide)).trans fmt) pos (buf.same fa.mem)
  have call := Interactive.Entry.Scan.Extended.segment_exec call
  rw [step] at ptr
  obtain ⟨u,rfl⟩ : ∃ u, g = u+1+5+leading (packed xs)*5+2 :=
    ⟨g-(8+leading (packed xs)*5),by omega⟩
  let c := (b.put .X4 (b.get .X19)).put .X30 textpc%L.loadNumber_16
  have fc : Frame b c [.X4,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have src : PointerAt last (packed xs) c := ⟨cur.fits,size,after.same (fc.mem.trans (fb.mem.trans fa.mem)),
    by unfold c;rw [get_put,ite_eq_right (by decide),get_put,ite_eq_left rfl,ptr];rfl⟩
  obtain ⟨t,ft,here,read⟩ := runSpaces check src (u+1)
  rw [valid.bytes] at here
  rw [show CPU.returnPC c .X30 = textpc%L.loadNumber_16 by simp [CPU.returnPC,c,get_put];rfl] at read
  have f : Frame b t nextRegs := (fc.weaken (by decide)).trans (ft.weaken (by decide))
  refine ⟨u,t,by omega,?_,((fa.weaken (by decide)).trans (fb.weaken (by decide))).trans
    (f.weaken (by decide)),here,held.frame f⟩
  rw [more (textstep%L.loadNumber s),more (textstep%L.loadNumber_4 a)]
  change exec (j+59) textpc%L.readPacked (a.put .X30 textpc%L.loadNumber_8) = _ at call
  rw [call,more (textstep%L.loadNumber_8 b),more (textstep%L.loadNumber_12 _),
    read,more (textstep%L.loadNumber_16 _)]

end Number


end GWBasic.Proofs.Text.Expression
