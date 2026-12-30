import GWBasic.Proofs.Text.Expression.Binary.Strings.Move

/-! After i matching byte pairs the comparison proceeds on the unexamined suffixes. -/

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


structure Suffix (d : MachineData) (p : Word) (i : Nat) (cs : List Char) : Prop where
  slot : p.toNat < 256
  short : i + cs.length < 256
  bytes : ∀ c ∈ cs, c.toNat ≤ 255
  data : ∀ j (h : j < cs.length), HasByte d (cell p (i+(j+1))) cs[j].toNat.toUInt8

theorem suffix (slot : StringAt d p x) : Suffix d p 0 x.toList := by
  refine ⟨slot.slot,by simpa [String.length_toList] using slot.short,slot.bytes,?_⟩
  intro j hj
  have b := slot.chars j (by simpa [Variables.chars] using hj)
  simpa [Variables.chars,HasByte,cell] using b

theorem Suffix.keep (h : Suffix d p i cs) (upper : CPU.PreservesUpper d e) :
    Suffix e p i cs :=
  ⟨h.slot,h.short,h.bytes,fun j hj => keepCell (h.data j hj) h.slot (by have := h.short;omega) upper⟩

theorem Suffix.head (h : Suffix d p i (c::cs)) :
    HasByte d (cell p (i+1)) c.toNat.toUInt8 :=
  h.data 0 (by simp)

theorem Suffix.tail (h : Suffix d p i (c::cs)) : Suffix d p (i+1) cs := by
  have le := h.short
  rw [List.length_cons] at le
  refine ⟨h.slot,by omega,fun x mem => h.bytes x (List.mem_cons_of_mem _ mem),?_⟩
  intro j hj
  rw [show i+1+(j+1) = i+(j+1+1) by omega]
  exact h.data (j+1) (by simp;omega)

structure Scan (s : CPU.State) (d : MachineData) (p q : Word) (i : Nat) (cs ds : List Char) : Prop where
  left : Suffix d p i cs
  right : Suffix d q i ds
  index : s.get .X8 = .ofNat 64 i
  first : s.get .X19 = address p
  second : s.get .X20 = address q
  len : s.get .X21 = .ofNat 64 (i+cs.length)
  size : s.get .X22 = .ofNat 64 (i+ds.length)

theorem Scan.keep {rs : List XReg} (h : Scan s d p q i cs ds) (fr : Frame s t rs)
    (upper : CPU.PreservesUpper d e)
    (same : ∀ r ∈ [XReg.X8,.X19,.X20,.X21,.X22], r ∉ rs := by decide) :
    Scan t e p q i cs ds :=
  ⟨h.left.keep upper,h.right.keep upper,(fr.reg _ (same _ (by decide))).trans h.index,
    (fr.reg _ (same _ (by decide))).trans h.first,(fr.reg _ (same _ (by decide))).trans h.second,
    (fr.reg _ (same _ (by decide))).trans h.len,(fr.reg _ (same _ (by decide))).trans h.size⟩

theorem cmp (c f : Char) : compare c f =
    if c.toNat < f.toNat then .lt else if c.toNat = f.toNat then .eq else .gt := by
  change compareOfLessAndEq c f = _
  simp only [Char.toNat_inj]
  simp only [compareOfLessAndEq,Char.lt_def,UInt32.lt_iff_toNat_lt,Char.toNat]

end GWBasic.Proofs.Text.Expression.Binary.Strings
