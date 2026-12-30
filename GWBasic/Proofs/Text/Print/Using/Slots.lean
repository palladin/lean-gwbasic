import GWBasic.Proofs.Text.Print.Using.Fraction
import GWBasic.Proofs.Text.Print.Using.View
import GWBasic.Proofs.Text.Expression.Calls.Write
import GWBasic.Proofs.Text.Terminal.Optional

/-! The mask is kept in its original string slot. Stack writes record pointers into it without copying either literal. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}
open Expression.Calls (Space Slot)
open Spec.Text (Field)
variable {fmt : Field}

open ImageIndex (opcode codeSize)
variable {pat : Pattern} {off cols col : Nat} {str : String}

open Entry.Flow (head packed size)
open Entry.Store.Extended (CodeOK)
open Entry.Packed (Holds)
open Statement (Fragment Cursor)
open Expression (Stack args rest budget Input Success Top Consumed)
open Expression.Temps (Kept Count skipCost)
open Spec (Code Datum)
open Spec.Session (perform lift)
open Evaluation (Focus)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {stop : Nat} {xs ys raw tail : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}

variable {mask : String} {ls : List Char}

open Expression (address StringAt)


def fieldAddress (p : Word) (str : String) : Word :=
  address p + 1 + .ofNat 64 (literal str.toList).length

def tailAddress (p : Word) (str : String) : Word :=
  fieldAddress p str + .ofNat 64 (fieldWidth (atField str.toList))

structure Left (p : Word) (mask : String) (d : MachineData) : Prop where
  slot : StringAt d p mask
  ptr : Slot d sp (address p+1)
  len : Slot d (sp+8) (.ofNat 64 (literal mask.toList).length)

structure Both (p : Word) (mask : String) (d : MachineData) : Prop extends Left p mask d where
  last : Slot d (sp+16) (tailAddress p mask)
  size : Slot d (sp+24) (.ofNat 64 (afterField (atField mask.toList)).length)

theorem Left.keep (h : Left p mask d) (k : CPU.PreservesUpper d e) : Left p mask e :=
  ⟨h.slot.keep k,h.ptr.keep (by decide) k (by decide),h.len.keep (by decide) k (by decide)⟩

theorem Both.keep (h : Both p mask d) (k : CPU.PreservesUpper d e) : Both p mask e :=
  ⟨h.toLeft.keep k,h.last.keep (by decide) k (by decide),h.size.keep (by decide) k (by decide)⟩

theorem View.same (h : View w env shadow r loc lines stop n xs pc s m)
    (last : At n dst s u) (space : Space u.data sp) (k : Expression.Calls.Preserved 262144 m.data u.data) :
    View w env shadow r loc lines stop n xs dst s u :=
  ⟨h.ok,h.input,h.source,k.active h.active (rs:=[]) .refl last space,h.cursor,last.area.count,h.capacity⟩

theorem assembled (ok : fieldWidth (atField mask.toList) ≤ 24) (old : p.toNat < n)
    (saved : Both p mask d) (width : Slot d (sp+32) (.ofNat 64 (fieldWidth (atField mask.toList))))
    (places : Slot d (sp+40) (.ofNat 64 (decimals (afterWhole (atField mask.toList)) - 1))) :
    Resident (pattern p mask ok) n d := by
  refine ⟨saved.slot,old,by decide,by decide,by decide,?_⟩
  intro i v mem
  simp only [Pattern.slots,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals refine ⟨by decide,by decide,?_⟩
  · exact saved.ptr
  · simp only [pattern,formatOf,String.length_ofList];exact saved.len
  · simp only [Pattern.suffix,Pattern.base,pattern,BitVec.ofNat_add,←BitVec.add_assoc];exact saved.last
  · simp only [pattern,formatOf,String.length_ofList];exact saved.size
  · exact width
  · exact places

end GWBasic.Proofs.Text.Print.Using
