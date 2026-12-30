import GWBasic.Proofs.Text.Expression.Builtin.Route

/-! Restore the function tag after evaluating the first argument. A missing delimiter prevents a unary conversion from running. -/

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


open Spec.Expression (closing unary)

def unaryCall (f : Fn) (v : Datum) (xs : Code) : Spec.Action (Datum × Code) := do
  let tail ← closing xs
  return (← unary f.name v,tail)

theorem single (simple : multiple f = false) :
    afterFirst w fuel f v xs = unaryCall f v xs := by
  cases f <;> first | rfl | contradiction

theorem wrong (h : Input r xs) (bad : ¬CorrectArity f xs) :
    afterFirst w fuel f v (args xs) = throw (.basic .syntaxError) := by
  obtain ⟨singleArg,other⟩ := not_or.mp bad
  have no : ¬∃ ts, args xs = .char ')' :: ts := mt (h.toTail.toTokens.begins 41).mpr other
  rw [single (by simpa using singleArg),unaryCall,closing]
  · rfl
  · exact fun ts eq => no ⟨ts,eq⟩

def Operation (P : Invariant) (f : Fn) : Prop :=
  ∀ {w shadow env r loc lines last target dst st n xs ys s m v gas fuel}
    (c : Context st dst f) (pending : Spec.Pending) (k : Success),
    Parse P fuel →
    Consumed xs ys →
    Top w env shadow r loc lines last target c.stack n ys (site f) s m →
    ValueAt st.floor n s m.data v → CorrectArity f ys → 4 * (args ys).length + 2 ≤ fuel →
    budget st ys + f.reserve + 575 ≤ gas → Next P w shadow r loc lines last dst st xs pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (afterFirst w fuel f v (args ys)) k) (Console.cycle .terminal gas (.running none m))

theorem after (repair : Correction P) (op : Operation P f) : After P f := by
  intro w shadow env r loc lines last target dst st n xs ys s m v gas fuel c pending k sub
    used h val depth enough cont
  obtain ⟨i,rfl⟩ := splitGas gas 21
  have slot : Slot m.data (c.p+32) (CPU.widen f.byte) :=
    (h.stack.native.saved _ _ (List.mem_append_left st.slots (by simp [Context.slots]))).2.2
  obtain ⟨a,ha,ka,x⟩ := Calls.one h.machine (Calls.Space.live h) .X3 32 slot (i+20)
  let d := s.put .X3 (CPU.widen f.byte)
  have read : Frame s d [.X3] := Frame.refl.put (by decide)
  obtain ⟨t,fr,path⟩ := route (s := d) (f := f) (by simp [d,get_put])
    ((read.reg _ (by decide)).trans h.cursor.head)
  obtain ⟨g,u,le,hu,ku,y⟩ := ha.walk path i
  have all := read.trans (fr.weaken (by decide))
  have top := h.move all hu (ka.trans ku)
  rw [x,y]
  by_cases ok : CorrectArity f ys
  · rw [ite_eq_left ok] at top
    exact op c pending k sub used top (val.keep all (ka.trans ku)) ok depth (by omega) cont
  rw [ite_eq_right ok] at top
  rw [wrong h.input ok]
  exact top.active.syntaxError repair pending (by unfold budget at enough;omega)

end Builtin

end GWBasic.Proofs.Text.Expression
