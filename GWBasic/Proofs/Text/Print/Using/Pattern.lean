import GWBasic.Proofs.Text.Print.Using.Value
import GWBasic.Proofs.Text.Print.StringRow

/-! A parsed mask lives in one temporary string slot. Its six stack words identify both literal strings and the numeric format. -/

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


structure Pattern where
  key : Word
  mask : String
  fmt : Field
  off : Nat
  prior : fmt.before.toList = mask.toList.take fmt.before.length
  later : fmt.after.toList = mask.toList.drop off
  fits : fmt.before.length + fmt.after.length ≤ mask.length
  fractional : fmt.places ≤ 24
  whole : fmt.width ≤ 24

def Pattern.base (pat : Pattern) := Expression.address pat.key + 1
def Pattern.suffix (pat : Pattern) := pat.base + BitVec.ofNat 64 pat.off

def Pattern.slots (pat : Pattern) : List (Nat × Word) :=
  [(sp,pat.base),(sp+8,.ofNat 64 pat.fmt.before.length),
   (sp+16,pat.suffix),(sp+24,.ofNat 64 pat.fmt.after.length),
   (sp+32,.ofNat 64 pat.fmt.width),(sp+40,.ofNat 64 pat.fmt.places)]

structure Resident (pat : Pattern) (n : Nat) (d : MachineData) : Prop where
  slot : Expression.StringAt d pat.key pat.mask
  earlier : pat.key.toNat < n
  native : Expression.Stack.Native sp pat.slots d

variable {pat : Pattern}

theorem Resident.keep (h : Resident pat n d) (k : CPU.PreservesUpper d e) : Resident pat n e :=
  ⟨h.slot.keep k,h.earlier,h.native.keep (Expression.Temps.Kept.upper (n:=n) k)⟩

theorem Resident.read (h : Resident pat n d) (i : Nat) (w : Word) (mem : (i,w) ∈ pat.slots) :
    Slot d i w := (h.native.saved i w mem).2.2

theorem take (buf : Buffer d p cs) (i : Nat) : Buffer d p (cs.take i) := by
  refine ⟨fun a mem => buf.bytes a (List.mem_of_mem_take mem),?_⟩
  intro j hj
  rw [List.getElem_take]
  exact buf.data j _

theorem dropBuffer (buf : Buffer d p cs) (i : Nat) : Buffer d (p+.ofNat 64 i) (cs.drop i) := by
  refine ⟨fun a mem => buf.bytes a (List.mem_of_mem_drop mem),?_⟩
  intro j hj
  rw [List.getElem_drop,BitVec.add_assoc,←BitVec.ofNat_add]
  exact buf.data (i+j) _

theorem Resident.before (h : Resident pat n d) : Buffer d pat.base pat.fmt.before.toList := by
  rw [pat.prior]
  exact take (buffer h.slot) _

theorem Resident.after (h : Resident pat n d) : Buffer d pat.suffix pat.fmt.after.toList := by
  rw [pat.later]
  exact dropBuffer (buffer h.slot) _

end GWBasic.Proofs.Text.Print.Using
