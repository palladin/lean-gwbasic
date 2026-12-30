import GWBasic.Proofs.Text.Expression.Builtin.Repeat.Value
import GWBasic.Proofs.Text.Expression.Builtin.FirstByte
import GWBasic.Proofs.Text.Expression.Builtin.Address

/-! STRING$ accepts a numeric byte or the first character of a nonempty string. -/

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

verify_text L.repeatString_24 .. L.repeatString_40
verify_text L.repeatFirst .. L.repeatFirst

theorem numeric {z : Spec.Value} (h : Top w env shadow r loc lines last target (withCount c count)
    n xs textpc%L.repeatString_32 s m)
    (held : Holds s z) (len : count ≤ 255) (repair : Correction P)
    (enough : budget st xs + 381 ≤ gas) (cont : Result P w shadow r loc lines last c xs pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (repeatCharacter count (.num z)) done) (Console.cycle .terminal gas (.running none m)) := by
  simp only [repeatCharacter]
  rw [Action.bind]
  apply Coercion.byteCall repair pending _ h (.num held) (next := textpc%L.repeatString_36)
    (textstep%L.repeatString_32 s) enough (by unfold budget;omega)
  intro t u i g top value small le
  have room := le
  unfold budget at room
  obtain ⟨j,rfl⟩ := splitGas g (4*count+16)
  let q := t.put .X19 (t.get .X17)
  have fr : Frame t q [.X19] := Frame.refl.put (by decide)
  obtain ⟨a,ha,ka,xa⟩ := top.machine.step (textstep%L.repeatString_36 t) (j+4*count+15)
  obtain ⟨b,hb,kb,xb⟩ := ha.step (textstep%L.repeatString_40 q) (j+4*count+14)
  have code : (Char.ofNat i).toNat = i := by
    have := Entry.Reader.char_code i.toUInt8
    rwa [show i.toUInt8.toNat = i from Nat.mod_eq_of_lt (by omega)] at this
  have reg : CPU.byte (q.get .X19) = (Char.ofNat i).toNat.toUInt8 := by
    unfold q
    rw [get_put,ite_eq_left rfl,value,code,←widen _ (by omega)]
    exact (by decide +kernel : ∀ b : UInt8, CPU.byte (CPU.widen b) = b) _
  obtain ⟨y,e,wait,val,run⟩ := write (top.move fr hb (ka.trans kb)) len (by omega : (Char.ofNat i).toNat ≤ 255) reg j
  rw [←Nat.add_assoc,xa,xb,run]
  exact cont wait val (by omega)

theorem text (h : Top w env shadow r loc lines last target (withCount c count) n xs textpc%L.repeatFirst s m)
    (tag : s.get .X15 = 1) (slot : StringAt m.data (s.get .X17) x) (len : count ≤ 255)
    (repair : Correction P) (enough : budget st xs ≤ gas)
    (cont : Result P w shadow r loc lines last c xs pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (repeatCharacter count (.str x)) done) (Console.cycle .terminal gas (.running none m)) := by
  have room := enough
  unfold budget at room
  obtain ⟨j,rfl⟩ := splitGas gas (4*count+23)
  obtain ⟨q,a,ha,ptr,slot',xa⟩ := addressOf h (next := textpc%L.repeatFirst_4)
    (textstep%L.repeatFirst s) tag slot (j+4*count+17)
  obtain ⟨t,b,fr,hb,string,xb⟩ := nonempty ha slot' ptr (j+4*count+15)
  rw [←Nat.add_assoc,xa,xb,repeatCharacter]
  cases chars : x.toList with
  | nil =>
    rw [chars,ite_eq_left rfl] at hb
    exact hb.active.fail repair .illegal pending (by omega)
  | cons ch cs =>
    rw [chars,ite_eq_right (by simp)] at hb
    obtain ⟨d,hd,kd,xd⟩ := firstByte hb string ((fr.reg _ (by decide)).trans ptr) .X19 chars (j+4*count+14)
    let v := t.put .X19 (CPU.widen ch.toNat.toUInt8)
    have fd : Frame t v [.X19] := Frame.refl.put (by decide)
    have reg : CPU.byte (v.get .X19) = ch.toNat.toUInt8 := by
      unfold v
      rw [get_put,ite_eq_left rfl]
      exact (by decide +kernel : ∀ b : UInt8, CPU.byte (CPU.widen b) = b) _
    have bound := slot.bytes ch (by simp [chars])
    obtain ⟨y,e,wait,val,run⟩ := write (hb.move fd hd kd) len bound reg j
    rw [xd,run]
    exact cont wait val (by omega)

end Repeat

end Builtin

end GWBasic.Proofs.Text.Expression
