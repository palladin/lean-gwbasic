import GWBasic.Proofs.Text.Expression.Builtin.Unary
import GWBasic.Proofs.Text.Expression.Builtin.Integer
import GWBasic.Proofs.Text.Expression.Coercion.Call
import GWBasic.Proofs.Text.Expression.Reserve

/-! CHR$ stores the exact byte that passed the integer and range checks. -/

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


verify_text L.character .. L.character_12
verify_text L.character_24 .. L.character_24

theorem characterValue (h : Top w env shadow r loc lines last target c.stack n xs textpc%L.character_4 s m)
    (byte : s.get .X17 = BitVec.ofNat 64 a) (bound : a ≤ 255) (gas : Nat) :
    ∃ t u, Waiting w env shadow r loc lines last c (n+1) xs textpc%L.functionDone t u ∧
      ValueAt st.floor (n+1) t u.data (.str (String.singleton (Char.ofNat a))) ∧
      Console.cycle .terminal (gas+16) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have small : n < 256 := by have := h.capacity;omega
  let q := s.put .X19 (s.get .X17)
  obtain ⟨b,h₁,k₁,x₁⟩ := h.machine.step (textstep%L.character_4 s) (gas+15)
  obtain ⟨t,z,fr,h₂,idx,pos,tag,_,k₂,x₂⟩ := Temps.call h₁ small (dst := textpc%L.character_12)
    (textstep%L.character_8 q) (gas+4)
  have ch : t.get .X19 = CPU.widen a.toUInt8 := by
    rw [fr.reg _ (by decide),widen _ (by omega)]
    simp [get_put,byte]
  obtain ⟨v,u,g,h₃,len,data,k₃,x₃⟩ := Temps.singleAt h₂ small pos ch gas
    (dst := textpc%L.functionDone) (textstep%L.character_12 t) (textstep%L.character_24 (t.put .X0 1))
  have all : Frame s v Temps.keyRegs :=
    ((Frame.refl.put (by decide)).trans (fr.weaken (by decide))).trans (g.weaken (by decide))
  have key : Temps.Key n (some a.toUInt8) v u.data :=
    ⟨(g.reg _ (by decide)).trans tag,(g.reg _ (by decide)).trans idx,len,
      fun b eq => by cases eq;exact data⟩
  have one := key.returned small
  rw [Temps.keyText,show a.toUInt8.toNat = a from Nat.mod_eq_of_lt (by omega)] at one
  refine ⟨v,u,Waiting.ofTop h all h₃ (((Kept.upper k₁).trans k₂).trans k₃) (by omega) (by omega),
    ⟨one,?_⟩,x₁.trans (x₂.trans x₃)⟩
  intro str _
  have floor : st.floor ≤ n := h.stack.floor
  rw [key.idx,BitVec.toNat_ofNat];omega

theorem characterBody (repair : Correction P) : Unary P .chr := by
  intro w shadow env r loc lines last target dst st n xs s m v gas c pending done h val _ enough cont
  change Matches _ (perform _ _ _ _ (v.natural 255 >>= fun i =>
    pure (Datum.str (String.singleton (Char.ofNat i)))) done) _
  rw [Action.bind]
  apply Coercion.byteCall repair pending _ h val.result (next := textpc%L.character_4)
    (textstep%L.character s) (need := budget st xs) (by omega) (by unfold budget;omega)
  intro t u i g top value small le
  unfold budget at le
  obtain ⟨j,rfl⟩ := splitGas g 16
  obtain ⟨y,z,wait,returned,eq⟩ := characterValue top value small j
  rw [eq]
  exact cont wait returned (by unfold budget;omega)

theorem character (repair : Correction P) : Operation P .chr :=
  unary repair rfl (characterBody repair)

end Builtin

end GWBasic.Proofs.Text.Expression
