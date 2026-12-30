import GWBasic.Proofs.Text.Terminal.Word

/-! Fields are collected in source order. Unwritten slots and omitted arguments have the same sentinel. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}

open High (storeBytes)
open Evaluation (Focus)
open Expression (Caller)
variable {off : Nat}

inductive Setting
  | screen | color | width | locate
  deriving DecidableEq

def Setting.tag : Setting → Nat
  | .screen => 153 | .color => 154 | .width => 155 | .locate => 156

def Setting.name : Setting → String
  | .screen => "SCREEN" | .color => "COLOR" | .width => "WIDTH" | .locate => "LOCATE"

abbrev Args := List (Option Nat)

def slot (i : Nat) := 464+2*i
def address (i : Nat) := BitVec.ofNat 64 (65536+slot i)
def field (vs : Args) (i : Nat) := vs[i]?.join
def code (v : Option Nat) := v.getD 256
def Small (v : Option Nat) := ∀ j, v = some j → j ≤ 255

def Contains (d : MachineData) (i : Nat) (v : Option Nat) :=
  Mem.loadBytes d.dmem (address i) 2 = some (littleEndian (code v) 2)

structure Slots (d : MachineData) (key : Setting) (vs : Args) : Prop where
  command : HasWord d 65992 key.tag
  small : ∀ i, Small (field vs i)
  read : ∀ i, i < 3 → Contains d i (field vs i)

variable {key : Setting} {vs : Args} {x : Option Nat}

theorem Small.le (h : Small x) : code x ≤ 256 := by
  cases ‹Option Nat› with
  | none => exact Nat.le_refl _
  | some i => exact Nat.le_trans (h i rfl) (by decide)

theorem location (le : i < 3) : (address i).toNat = 66000 + 2*i := by
  rw [address,BitVec.toNat_ofNat,slot];omega

theorem Slots.keep (h : Slots d key vs) (k : Caller.Fields d e) : Slots e key vs := by
  refine ⟨(k _ _ (by decide) (by decide)).trans h.command,h.small,fun i lt => ?_⟩
  have := location lt
  exact (k (address i) 2 (by omega) (by omega)).trans (h.read i lt)

theorem field_next (vs : Args) (x : Option Nat) (i : Nat) :
    field (vs ++ [x]) i = if i = vs.length then x else field vs i := by
  unfold field
  rw [List.getElem?_append]
  split
  · rw [ite_eq_right (by omega)]
  · rw [List.getElem?_eq_none (by omega : vs.length ≤ i)]
    by_cases eq : i = vs.length
    · simp [eq]
    rw [List.getElem?_eq_none (by simp;omega),ite_eq_right eq]

theorem Slots.omit (h : Slots d key vs) : Slots d key (vs++[none]) := by
  have eq (i : Nat) : field (vs++[none]) i = field vs i := by
    rw [field_next]
    split
    · subst i; simp [field]
    · rfl
  refine ⟨h.command,fun i => ?_,fun i lt => ?_⟩
  · rw [eq];exact h.small i
  · rw [eq];exact h.read i lt

def put (d : MachineData) (i value : Nat) :=
  storeBytes d (address i) (littleEndian value 2)

theorem changed (i value : Nat) (fit : i < 3) : Buffer (address i) (littleEndian value 2) := by
  have := location fit
  exact ⟨by omega,by rw [show (littleEndian value 2).length = 2 by rfl];omega⟩

theorem stored (d : MachineData) (i : Nat) (x : Option Nat) :
    Contains (put d i (code x)) i x :=
  High.readBytes _ _ _ (by change 2 ≤ 2^64;decide)

theorem other (d : MachineData) (fit : i < 3) (lt : j < 3) (ne : j ≠ i)
    (value : Nat) (h : Contains d j x) : Contains (put d i value) j x := by
  have := location fit
  have := location lt
  have len : (littleEndian value 2).length = 2 := rfl
  exact (High.otherBytes d (littleEndian value 2) 2 (p:=address i) (q:=address j)
    (by omega) (by omega) (by omega)).trans h

theorem tagKept (fit : i < 3) (value : Nat) (h : HasWord d 65992 a) :
    HasWord (put d i value) 65992 a := by
  have := location fit
  have len : (littleEndian value 2).length = 2 := rfl
  exact (High.otherBytes d (littleEndian value 2) 8 (p:=address i) (q:=65992)
    (by omega) (by decide) (by right;change 66000 ≤ (address i).toNat;omega)).trans h

theorem Slots.append (h : Slots d key vs) (fit : vs.length < 3) (ok : i ≤ 255) :
    Slots (put d vs.length i) key (vs++[some i]) := by
  refine ⟨tagKept fit _ h.command,fun j => ?_,fun j lt => ?_⟩ <;> rw [field_next] <;> split
  · exact fun _ eq => (Option.some.inj eq) ▸ ok
  · exact h.small j
  · subst j;exact stored d vs.length (some i)
  · exact other d fit lt (by assumption) i (h.read j lt)

end GWBasic.Proofs.Text.Terminal
