import GWBasic.Proofs.Text.Expression.Calls.Byte

/-! Compose byteArgument with the continuation for an arbitrary following source suffix. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor)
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

namespace Calls
open Interactive.Entry (Scratch get_write)
variable {next : Int64} {rs : List XReg}


def byteAction (w : Spec.Workspace) (fuel : Nat) (xs : Code) : Spec.Action (Nat × Code) := do
  let (v,ys) ← parse w fuel 0 xs
  return (← v.natural 255,ys)

def ByteResult (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (next : Int64) (st : Stack) (xs : Code)
    (pending : Spec.Pending) (done : Action.Done (Nat × Code)) : Prop :=
  ∀ {env ys n s m a gas}, Consumed xs ys →
    Top w env shadow r loc lines last textpc%L.byteArgument_12 st n ys next s m →
    s.get .X17 = BitVec.ofNat 64 a → a ≤ 255 → budget st ys + 212 ≤ gas →
    Matches (Related P) (done env (env.state w pending) (a,args ys))
      (Console.cycle .terminal gas (.running none m))

theorem byteArgument (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending)
    (done : Action.Done (Nat × Code))
    (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (room : (st.push 0).room xs)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.byteArgument
      (s.put .X30 next.toUInt64.toBitVec)))
    (space : 196608 + 256 + 128 * (args xs).length + 16 ≤ st.sp)
    (depth : 4 * (args xs).length + 2 ≤ fuel) (enough : budget st xs + 722 ≤ gas)
    (cont : ByteResult P w shadow r loc lines last next st xs pending done)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (byteAction w fuel (args xs)) done)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 3
  obtain ⟨t,b,top,valid,step⟩ := boundedEntry .byte h bl space i plain
  rw [step,byteAction,Action.bind]
  apply argument sub pending _ top room (next := textpc%L.byteArgument_12)
    (textstep%L.byteArgument_8 _) depth (by change budget st xs + 719 ≤ i;omega)
  intro env' ys a s' m' v g used parsed held bound
  change budget st ys + 596 ≤ g at bound
  dsimp only
  rw [Action.bind]
  apply Coercion.byteCall repair pending _ parsed held.result (next := textpc%L.byteArgument_16)
    (textstep%L.byteArgument_12 _) (need := budget st ys + 215) (by omega) (by unfold budget;omega)
  intro q u j g' checked value small le
  obtain ⟨l,rfl⟩ := splitGas g' 3
  obtain ⟨v,z,back,num,eq⟩ := boundedReturn .byte checked valid h.stack.native.upper (by omega)
    (fun i x mem => (h.stack.native.saved i x mem).1) value l
  rw [eq]
  exact cont used back num small (by omega)

end GWBasic.Proofs.Text.Expression.Calls
