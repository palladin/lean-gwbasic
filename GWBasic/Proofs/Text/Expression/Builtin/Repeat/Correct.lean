import GWBasic.Proofs.Text.Expression.Builtin.Repeat.Choose

/-! Check STRING$ argument order, saved count, nested evaluation and the closing delimiter. -/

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

verify_text L.repeatString .. L.repeatString
verify_text L.repeatString_8 .. L.repeatString_20

def moreArgs (w : Spec.Workspace) (fuel count : Nat) (xs : Code) : Spec.Action (Datum × Code) := do
  let .char ',' :: more := xs | throw (.basic .syntaxError)
  let (v, tail) ← parse w fuel 0 more
  return (← repeatCharacter count v, ← Spec.Expression.closing tail)

theorem arguments (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (used : Consumed zs xs)
    (h : Top w env shadow r loc lines last target c.stack n xs textpc%L.repeatString_4 s m)
    (value : s.get .X17 = BitVec.ofNat 64 count) (len : count ≤ 255)
    (depth : 4 * (args xs).length + 2 ≤ fuel) (enough : budget st xs + 3 ≤ gas)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (moreArgs w fuel count (args xs)) k) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 3
  have fit : c.stack.sp + 40 + 8 ≤ 262144 := by
    change c.p + 40 + 8 ≤ 262144
    have := c.offset
    have := c.upper
    omega
  obtain ⟨b,hb,_,xb⟩ := Calls.remember h 40 .X17 (free _ _ (by decide) (by decide)) fit (i+2)
  rw [value] at hb
  obtain ⟨t,u,_,_,top,eq⟩ := Calls.check hb 44 textpc%L.repeatString_16
    (textstep%L.repeatString_8 _) (fun q => textstep%L.repeatString_12 q) i
  rw [xb,eq]
  by_cases ok : head xs = 44
  case neg =>
    rw [ite_eq_right ok] at top
    have no : ¬∃ ts, args xs = .char ',' :: ts := mt (h.input.toTail.toTokens.begins 44).mpr ok
    rw [moreArgs]
    · exact top.active.syntaxError repair pending (by unfold budget at enough;omega)
    · exact fun ts e => no ⟨ts,e⟩
  rw [ite_eq_left ok] at top
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ',' :: ts := Control.Path.symbol h.input.toTail.toTokens ok
  obtain ⟨input,comma,start⟩ := h.input.punct (by decide)
  have pay := Calls.price st h.input comma
  have := comma.shorter
  obtain ⟨j,rfl⟩ := splitGas i (skipCost ts)
  obtain ⟨y,d,_,_,ready,step⟩ := Calls.advance top (by decide)
    (next := textpc%L.repeatString_20) (textstep%L.repeatString_16 _) j
  rw [step,start,moreArgs,parse_trim w fuel 0 h.input.toTail.toTokens.tail input,Action.bind]
  apply Calls.argument sub pending _ ready (Calls.room hb.room comma)
    (next := textpc%L.repeatString_24) (textstep%L.repeatString_20 _) (by omega)
    (by change budget st (spaces ts) + 719 ≤ j;omega)
  intro env' ys n' s' m' v g consumed parsed held bound
  change budget st ys + 596 ≤ g at bound
  change Matches _ (perform _ _ _ _ (repeatCharacter count v >>= fun a => close a (args ys)) k) _
  rw [Action.bind]
  apply second (c := c) parsed held len repair (by omega)
  intro e l q z value' g' waiting val le
  exact finish repair pending k ((used.trans comma).trans consumed) waiting val le cont

theorem correct (repair : Correction P) : Operation P .string := by
  intro w shadow env r loc lines last target dst st n zs xs s m v gas fuel c pending k
    sub used h val _ depth enough cont
  change Matches _ (perform _ _ _ _ (v.natural 255 >>= fun count => moreArgs w fuel count (args xs)) k) _
  rw [Action.bind]
  apply Coercion.byteCall repair pending _ h val.result (next := textpc%L.repeatString_4)
    (textstep%L.repeatString s) (need := budget st xs + 3) (by omega) (by unfold budget;omega)
  intro t u i g top value small le
  exact arguments repair sub pending k used top value small depth le cont

end Repeat

end Builtin

end GWBasic.Proofs.Text.Expression
