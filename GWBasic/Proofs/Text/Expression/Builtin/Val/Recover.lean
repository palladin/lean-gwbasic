import GWBasic.Proofs.Text.Expression.Builtin.Val.Restore
import GWBasic.Proofs.Text.Expression.Builtin.Val.Source
import GWBasic.Proofs.Text.Expression.Builtin.String
import GWBasic.Proofs.Text.Expression.StackMemory

/-! Reconstruct the live program and variables after VAL has reused the input buffer. -/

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


variable {warn : Bool}

def adjusted (env : Runtime) (warn : Bool) :=
  env.move (if warn then 0 else env.column) (by split;decide;exact env.bound)

theorem ReturnedFromVal.stored (fr : ReturnedFromVal s t warn) (mem : Stored shadow s) : Stored shadow t := by
  refine ⟨mem.capacity,(fr.reg _ (by decide)).trans mem.current,?_,
    fr.low mem.listing (by decide) ?_,fr.low mem.idle (by decide) (by decide),mem.typed,?_⟩
  · rw [fr.reg _ (by decide)];exact mem.limit
  · have := mem.capacity;rw [program_size];omega
  · intro j k
    have len (v : Spec.Value) : (valueBytes v).length ≤ 8 := by
      cases v <;> simp [valueBytes,littleEndian]
    have := len (scalar shadow j k)
    have range : 512 ≤ slot j k ∧ slot j k < 876 := by cases k <;> simp [slot] <;> omega
    exact fr.low (mem.values j k) (by omega) (by omega)

theorem active (before : Active w env shadow loc lines pc s m c.p)
    (fr : ReturnedFromVal s t warn) (line : t.get .X12 = s.get .X12)
    (after : At n next t u) (stash : Stash c s m.data u.data) :
    Active w (adjusted env warn) shadow loc lines next t u c.p := by
  have k := stash.kept
  have mem := before.saved
  have vars : Variables env t u.data := mem.variables.keep (by
    intro i lo hi
    have one : bytesAt s i [s.read (.ofNat 64 i)] := bytesAt.cons.mpr ⟨rfl,bytesAt.nil⟩
    exact (bytesAt.cons.mp (fr.low one (by omega) (by simp;omega))).1)
    (k.lower _ _ (by decide) (by decide)) (k.lower _ _ (by decide) (by decide))
  have stack : u.data.regs.SP = UInt64.ofNat c.p := UInt64.toBitVec_inj.mp stash.sp.pointer
  have live : Live w env shadow next t u c.p :=
    ⟨⟨mem.table,mem.cells,mem.fits,k.persistent stash.sp mem.persistent,vars⟩,
      fr.stored before.stored,(fr.reg _ (by decide)).trans before.limit,
      ⟨after.rep,after.area.base,stack,(k.lower _ _ (by decide) (by decide)).trans before.here.slot,
        ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩⟩
  exact ⟨live,before.origin.keep (fr.reg _ (by decide)) line (fr.reg _ (by decide)),
    by cases warn <;> simp [adjusted,Runtime.move,fr.column,before.column],before.frames.preserve
      (fun buf region => fr.low buf (by omega) (by omega))⟩

theorem Restored.source (fr : Restored s t warn) (h : SourceAt w shadow r s loc lines last) :
    SourceAt w shadow r t loc lines last := by
  cases h with
  | direct buf =>
    refine .direct (fr.low buf (by decide) ?_)
    have := Statement.code_bound r.origin
    rw [List.length_append,List.length_singleton]
    omega
  | stored p b m k =>
    exact .stored p ((fr.reg _ (by decide)).trans b) ((fr.reg _ (by decide)).trans m)
      (fr.line.trans k)

theorem bounds (h : Top w env shadow r loc lines last target st n xs pc s m) :
    256 ≤ last - (packed xs).length ∧ last < 63600 := by
  have sub : (packed xs).length ≤ (Statement.code r.origin).length := by
    obtain ⟨ys,e⟩ := h.input.suffix.trans r.suffix
    rw [Statement.code,←e,List.flatMap_append,List.length_append]
    exact Nat.le_add_left _ _
  cases h.source with
  | direct =>
    unfold Fragment.stop
    have := Statement.code_bound r.origin
    omega
  | @stored pre post pos =>
    have fits := (h.active.recordAt pos).fits
    rw [Interactive.Entry.Store.Extended.record_length] at fits
    have lo : 1024 ≤ Control.address pre := Nat.le_add_right _ _
    unfold Control.stop
    change (packed xs).length ≤ (Interactive.Entry.Store.Extended.body r.origin.encoded).length at sub
    omega

theorem waiting (h : Top w env shadow r loc lines last target c.stack n xs pc s m)
    (fr : Restored s t warn) (after : At n next t u) (stash : Stash c s m.data u.data) :
    Waiting w (adjusted env warn) shadow r loc lines last c n xs next t u := by
  have dep : 196608 + 256 + 128 * (args xs).length ≤ c.p := h.depth
  have offset := c.offset
  refine ⟨h.ok,h.input,fr.source h.source,active h.active fr.toReturnedFromVal fr.line after stash,?_,
    after.area.count, Nat.le_succ_of_le h.capacity,⟨?_,?_,h.stack.floor,?_,stash.frames⟩,h.room,by omega,h.saved.free stash.kept.fields
      ⟨fun buf lo hi => fr.low buf lo (by omega)⟩⟩
  · have cur := h.cursor
    obtain ⟨lo,hi⟩ := bounds h
    refine ⟨cur.fits,cur.size,fr.low cur.data lo ?_,fr.cursor.trans cur.ptr,fr.look.trans cur.head⟩
    have := cur.size
    rw [List.length_append,List.length_singleton]
    omega
  · exact (fr.high h.stack.bytes (by decide) (by have := Stack.limit h.room;omega)).same rfl
  · rw [get_put,ite_eq_left rfl];rfl
  · intro j str mem
    obtain ⟨lt,slot⟩ := h.stack.saved j str mem
    exact ⟨lt,stash.kept.string slot⟩

end Val

end Builtin

end GWBasic.Proofs.Text.Expression
