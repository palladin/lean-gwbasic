import GWBasic.Proofs.Text.Expression.Builtin.Val.Save

/-! The final sign word is disjoint from the saved caller registers and from all older function frames. -/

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


structure Stash {st : Stack} {dst : Int64} {f : Fn} (c : Context st dst f)
    (s : CPU.State) (d e : MachineData) : Prop where
  sp : Space e c.p
  saved : Saved e c.p s
  frames : Stack.Native c.p c.stack.slots e
  kept : Calls.Preserved st.sp d e

variable {after : MachineData}

theorem Stash.keep (h : Stash c s d e) (k : CPU.PreservesUpper e after) :
    Stash c s d after :=
  ⟨h.sp.keep k,h.saved.keep k h.sp.lower (by have := c.offset;have := c.upper;omega),
    h.frames.keep (Temps.Kept.upper (n:=0) k),h.kept.trans (.upper k)⟩

theorem storeSign (h : At n pc t m) (old : Stash c s d m.data)
    (reg : Kraken.AArch64.XRegOrXzr) (gas : Nat)
    (op : ImageIndex.opcode pc = Calls.str reg 64 := by rfl)
    (code : index pc < ImageIndex.codeSize := by decide +kernel)
    (next : addressOK ImageIndex.codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) t u ∧ Stash c s d u.data ∧ Slot u.data (c.p+64) (Calls.value t reg) ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have off := c.offset
  have hi := c.upper
  obtain ⟨u,last',sp,ku,word,prev,eq⟩ := Calls.saveWord h old.sp reg 64
    (by omega : c.p+64+8 ≤ st.sp) hi gas op code next
  refine ⟨u,last',⟨sp,⟨prev _ _ (by omega) (.inl (by omega)) old.saved.look,
    prev _ _ (by omega) (.inl (by omega)) old.saved.cursor,
    prev _ _ (by omega) (.inl (by omega)) old.saved.line⟩,
    ⟨sp.lower,sp.upper,sp.aligned,?_⟩,old.kept.trans ku⟩,word,eq⟩
  intro j v mem
  obtain ⟨lo,up,read⟩ := old.frames.saved _ _ mem
  have := outside c j v mem
  exact ⟨lo,up,prev _ _ up (by omega) read⟩

def minusWord (neg : Bool) : Word := if neg then 45 else 0

structure Signed {st : Stack} {dst : Int64} {f : Fn} (c : Context st dst f)
    (s : CPU.State) (d e : MachineData) (neg : Bool) : Prop extends Stash c s d e where
  sign : Slot e (c.p+64) (minusWord neg)

theorem Signed.keep (h : Signed c s d e neg) (k : CPU.PreservesUpper e after) :
    Signed c s d after neg := by
  have := c.offset
  have := c.upper
  have := h.sp.lower
  exact ⟨h.toStash.keep k,h.sign.keep (by omega) k⟩

end Val

end Builtin

end GWBasic.Proofs.Text.Expression
