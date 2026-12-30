import GWBasic.Proofs.Text.Expression.Builtin.Integer

/-! LEN reads the length byte, including zero and all 255-byte strings. -/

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


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)
variable {c : Context st dst f} {target : Int64}
variable {done : Action.Done Datum} {x : String} {i : Word}


verify_text L.functionOpen_100 .. L.functionOpen_100
verify_text L.functionOpen_108 .. L.functionOpen_108

theorem lengthBody : StringBody P .len textpc%L.functionOpen_104 := by
  intro w shadow env r loc lines last target dst st n xs s m x i gas c pending done h slot ptr _ enough cont
  obtain ⟨j,rfl⟩ := splitGas gas 5
  obtain ⟨b,hb,kb,read⟩ := lengthByte h slot ptr .X17 (j+4)
  let t := s.put .X17 (CPU.widen x.length.toUInt8)
  obtain ⟨d,hd,kd,jump⟩ := hb.step (textstep%L.functionOpen_108 t) (j+3)
  have f : Frame s t [.X17] := Frame.refl.put (by decide)
  have val : t.get .X17 = .ofNat 64 x.length := by
    rw [show t = s.put .X17 (CPU.widen x.length.toUInt8) from rfl,get_put,ite_eq_left rfl]
    exact widen _ slot.short
  obtain ⟨z,u,last',value,eq⟩ := integer (h.move f hd (kb.trans kd)) val (by have := slot.short;omega) j
  rw [read,jump,eq]
  exact cont last' value (by omega)

theorem length (repair : Correction P) : Operation P .len :=
  unary repair rfl (string (f := .len) (next := textpc%L.functionOpen_104) repair
    (.inr (.inl rfl)) (fun s => textstep%L.functionOpen_100 s) lengthBody)

end Builtin

end GWBasic.Proofs.Text.Expression
