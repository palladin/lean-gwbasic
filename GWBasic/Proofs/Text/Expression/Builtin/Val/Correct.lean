import GWBasic.Proofs.Text.Expression.Builtin.Val.Recover

/-! VAL preserves the surrounding expression on return and uses the original line for radix overflow. -/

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


def asNumber (act : Spec.Action Spec.Value) : Spec.Action Datum := do
  return .num (← act)

theorem respond (neg warn : Bool) (x : Spec.Value) (done : Action.Done Datum) :
    perform .terminal (env.state w pending) loc env (asNumber (reply neg warn x)) done =
      output (message warn) (done env ((adjusted env warn).state w pending) (.num (if neg then x.negate else x))) := by
  cases warn with
  | false => rfl
  | true =>
    rw [asNumber,reply,Action.bind]
    simp only [ite_true]
    rw [Action.bind,Action.write]
    rfl

theorem deliver {act : Spec.Action Spec.Value} (repair : Correction P)
    (h : Top w env shadow r loc lines last target c.stack n xs pc s m)
    (mem : Memory s t) (old : Signed c s m.data u.data neg)
    (res : Parsed n (budget st xs - 294000) gas t u neg act)
    (cont : Result P w shadow r loc lines last c xs pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (asNumber act) done)
      (cycle gas u) := by
  cases res with
  | @ok g y a v warn le fr after upper val small eq =>
    have bound := le
    unfold budget at bound
    obtain ⟨j,rfl⟩ := splitGas g 7
    have saved := old.keep upper
    obtain ⟨l,z,b,low,restored,last',held,kept,run⟩ :=
      restore after saved ((mem.toProtected.warn warn).trans fr) val small j
    have wait := waiting h restored last' (saved.toStash.keep kept)
    rw [respond,eq]
    apply Interactive.Entry.output_match
    unfold cycle
    rw [run]
    exact cont wait ⟨.num held,fun _ => nofun⟩ (by omega)
  | error le fr after upper number eq =>
    rw [eq]
    have live := active h.active (returned (warn:=false) (mem.toProtected.trans fr)) (number.trans mem.line) after
      (old.toStash.keep upper)
    exact live.fail repair .overflow pending (by unfold budget at le;omega)

theorem body (repair : Correction P) : StringBody P .val textpc%L.parseValue_4 := by
  intro w shadow env r loc lines last target dst st n xs s m x i gas c pending done h slot ptr _ enough cont
  change budget st xs + 495000 + 569 ≤ gas at enough
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨a,ha,ka,saved,ea⟩ := save h j
  have old : Stash c s m.data a.data := ⟨Space.live ha,saved,ha.stack.native,ka⟩
  obtain ⟨k,rfl⟩ := splitGas j 3068
  obtain ⟨l,y,b,le,fy,hb,input,kb,eb⟩ := copy ha (ka.string slot) ptr k
  obtain ⟨q,rfl⟩ := splitGas l 7
  obtain ⟨g,t,u,low,ft,last',sign,buf,eq⟩ := signs hb (old.keep kb) input q
  have res : Parsed n (budget st xs - 294000) g t u (minus (clean x)) (Spec.Expression.val x) := by
    rw [parsedText slot]
    exact dispatch last' buf (noSpace x) (unsignedSign _) (by unfold budget at enough ⊢;omega)
  rw [ea,eb,eq]
  exact deliver repair h (fy.trans ft) sign res cont

theorem correct (repair : Correction P) : Operation P .val :=
  unary repair rfl (string (next := textpc%L.parseValue_4) repair (.inr (.inr rfl))
    (fun s => textstep%L.parseValue s) (body repair))

end Val

end Builtin

end GWBasic.Proofs.Text.Expression
