import GWBasic.Proofs.Text.Expression.Builtin.Val.Stash

/-! Save a negative sign only for an initial minus and advance past either sign. -/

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


namespace Val
open Interactive.Entry (Scratch encoded)

variable {e : MachineData} {j p : Nat} {bs : List UInt8} {b : UInt8} {neg : Bool} {v : Spec.Value}


open Interactive.Entry (compared compared_eq)

verify_text L.valueStart_16 .. L.valueStart_20
verify_text L.valueStart_28 .. L.positiveValue_4

def minus (bs : List UInt8) := bs.headD 0 == 45
def skip (bs : List UInt8) := bs.headD 0 = 45 ∨ bs.headD 0 = 43
instance (bs : List UInt8) : Decidable (skip bs) := by unfold skip;infer_instance

def firstIndex (bs : List UInt8) := if skip bs then 1 else 0
def digits (bs : List UInt8) := bs.drop (firstIndex bs)

theorem signs (h : At n textpc%L.valueStart_12 t m) (old : Stash c s d m.data)
    (input : InputAt t 0 bs) (gas : Nat) :
    ∃ g r u, gas ≤ g ∧ Memory t r ∧ At n textpc%L.valueDigit r u ∧
      Signed c s d u.data (minus bs) ∧ InputAt r (firstIndex bs) (digits bs) ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,ha,sa,zero,ea⟩ := storeSign h old .XZR (gas+6)
  let q := compared t .X1 45
  have fq : Frame t q [] := Frame.refl.cmp
  have minusEq : q.equal = true ↔ bs.headD 0 = 45 := by
    rw [compared_eq,beq_iff_eq,input.head]
    exact (by decide +kernel : ∀ b : UInt8, CPU.widen b = 45 ↔ b = 45) _
  obtain ⟨l,hl,kl,el⟩ := ha.step (textstep%L.valueStart_16 t) (gas+5)
  obtain ⟨w,hw,kw,ew⟩ := hl.step (textstep%L.valueStart_20 q) (gas+4)
  have stash := sa.keep (kl.trans kw)
  rw [ea,el,ew]
  by_cases neg : bs.headD 0 = 45
  · rw [ite_eq_right (by simp [minusEq.mpr neg])] at hw
    obtain ⟨b,hb,sb,one,eb⟩ := storeSign hw stash (.reg .X1) (gas+3)
    have sign : Signed c s d b.data (minus bs) := by
      refine ⟨sb,?_⟩
      have eq : Calls.value q (.reg .X1) = minusWord (minus bs) := by
        change q.get .X1 = _
        rw [fq.reg _ (by decide),input.head,neg,minusWord,minus,neg];rfl
      rw [eq] at one;exact one
    obtain ⟨y,hy,ky,ey⟩ := hb.step (textstep%L.valueStart_28 q) (gas+2)
    cases bs with
    | nil => exact False.elim ((by decide : ¬([] : List UInt8).headD 0 = 45) neg)
    | cons hd bs =>
      obtain ⟨r,u,mem,last',buf,ku,eu⟩ := consume hy (input.keep fq) gas
      rw [digits,firstIndex,ite_eq_left (show skip (hd :: bs) from Or.inl neg)]
      exact ⟨gas,r,u,Nat.le_refl _,(Memory.frame fq).trans mem,last',sign.keep (ky.trans ku),buf,
        eb.trans (ey.trans eu)⟩
  rw [ite_eq_left (by rw [Bool.not_eq_true',←Bool.not_eq_true,minusEq];exact neg)] at hw
  let z := compared q .X1 43
  have fz : Frame t z [] := fq.cmp
  have plusEq : z.equal = true ↔ bs.headD 0 = 43 := by
    rw [compared_eq,fq.reg _ (by decide),beq_iff_eq,input.head]
    exact (by decide +kernel : ∀ b : UInt8, CPU.widen b = 43 ↔ b = 43) _
  obtain ⟨a₁,h₁,k₁,e₁⟩ := hw.step (textstep%L.positiveValue q) (gas+3)
  obtain ⟨a₂,h₂,k₂,e₂⟩ := h₁.step (textstep%L.positiveValue_4 z) (gas+2)
  have sign : Signed c s d a.data (minus bs) := by
    refine ⟨sa,?_⟩
    rw [minusWord,ite_eq_right (by simpa [minus] using neg)]
    exact zero
  have stable := sign.keep ((kl.trans kw).trans (k₁.trans k₂))
  rw [e₁,e₂]
  by_cases plus : bs.headD 0 = 43
  · rw [ite_eq_right (by simp [plusEq.mpr plus])] at h₂
    cases bs with
    | nil => exact False.elim ((by decide : ¬([] : List UInt8).headD 0 = 43) plus)
    | cons hd bs =>
      obtain ⟨r,u,mem,last',buf,ku,eu⟩ := consume h₂ (input.keep fz) gas
      rw [digits,firstIndex,ite_eq_left (show skip (hd :: bs) from Or.inr plus)]
      exact ⟨gas,r,u,Nat.le_refl _,(Memory.frame fz).trans mem,last',stable.keep ku,buf,eu⟩
  rw [ite_eq_left (by rw [Bool.not_eq_true',←Bool.not_eq_true,plusEq];exact plus)] at h₂
  rw [digits,firstIndex,ite_eq_right (by unfold skip;exact fun h => h.elim neg plus),List.drop_zero]
  exact ⟨gas+2,z,a₂,by omega,.frame fz,h₂,stable,input.keep fz,rfl⟩

end Val

end Builtin

end GWBasic.Proofs.Text.Expression
