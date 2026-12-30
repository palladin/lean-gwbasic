import GWBasic.Proofs.Text.Expression.Builtin.Repeat.Second

/-! The runtime tag determines whether the second argument is converted or read as a byte string. -/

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


namespace Repeat

open Temps (ptr start position plus)
open High (HasByte writeByte)
variable {j count : Nat} {ch : Char} {e : MachineData}
variable {c : Context st dst .string}
open Spec.Expression (repeatCharacter)

theorem second (h : Top w env shadow r loc lines last target (withCount c count)
    n xs textpc%L.repeatString_24 s m)
    (val : ValueAt st.floor n s m.data v) (len : count ≤ 255)
    (repair : Correction P) (enough : budget st xs + 383 ≤ gas)
    (cont : Result P w shadow r loc lines last c xs pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (repeatCharacter count v) done) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  let t := Entry.compared s .X15 1
  have fr : Frame s t [] := Frame.refl.cmp
  obtain ⟨a,ha,ka,xa⟩ := h.machine.step (textstep%L.repeatString_24 s) (j+1)
  obtain ⟨b,hb,kb,xb⟩ := ha.step (textstep%L.repeatString_28 t) j
  have top := h.move fr hb (ka.trans kb)
  have test : t.equal = true ↔ t.get .X15 = 1 := by
    rw [fr.reg _ (by decide)]
    unfold t
    rw [Entry.compared_eq,beq_iff_eq]
  rw [xa,xb]
  cases (val.keep fr (ka.trans kb)).result with
  | num held =>
    have bad : t.get .X15 ≠ 1 := by
      rw [held.width_eq]
      cases Spec.Value.kind _ <;> decide
    rw [ite_eq_right (mt test.mp bad)] at top
    exact numeric top held len repair (by omega) cont
  | str tag slot =>
    rw [ite_eq_left (test.mpr tag)] at top
    exact text top tag slot len repair (by omega) cont

theorem free (c : Context st dst f) (off : Nat) (lo : 40 ≤ off) (hi : off+8 ≤ 80) :
    Calls.Free c.stack off := by
  intro i val mem
  change i+8 ≤ c.p + off ∨ c.p + off + 8 ≤ i
  rcases List.mem_append.mp mem with now|prev
  · simp only [Context.slots,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at now
    rcases now with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  · have := c.older i val prev
    have := c.offset
    omega

end Repeat

end Builtin

end GWBasic.Proofs.Text.Expression
