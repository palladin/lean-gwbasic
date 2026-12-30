import GWBasic.Proofs.Text.Guest.Commit
import GWBasic.Proofs.Text.Guest.Find
import GWBasic.Proofs.Text.Evaluation.End

/-! POKE changes guest memory before checking for trailing input. -/

namespace GWBasic.Proofs.Text.Poke

open Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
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

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}

open Evaluation
open Guest (Lookup)
variable {off : Nat} {tail : Code}


verify_text L.pokeCommand .. L.pokeCommand_52
verify_text L.writeByte_4 .. L.writeByte_4

def store (off : Nat) (b : UInt8) (env : Spec.Environment) :=
  {env with bytes:=Guest.put (env.address off) b env.bytes}

def write (loc : Option Nat) (lines : List Spec.Line) (tail : Code) (off : Nat)
    (b : UInt8) (env : Spec.Environment) (st : Spec.State) (xs : Code) :=
  if (Guest.erase (env.address off) env.bytes).length < 512 then
    finish loc lines tail (store off b env) st xs
  else lift env (Spec.report .terminal st loc .memory)

theorem complete (h : Active w env shadow loc lines textpc%L.writeByte_4 s m)
    (src : SourceAt w shadow r s loc lines last) (cur : Cursor last (packed xs) s)
    (ok : CodeOK r.encoded.body) (input : Input r xs) (enough : 2000007 ≤ gas) :
    Matches (Related P) (finish loc lines (rest xs) env (env.state w pending) (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 1
  obtain ⟨u,ha,_,eq⟩ := h.advance (rs:=[]) .refl (textstep%L.writeByte_4 s) j
  rw [eq]
  exact finishStatement ok input.toTail input.aligned src ha cur pending (by omega)

theorem append (h : Focus w env shadow r loc lines last n xs textpc%L.pokeCommand_52 s m)
    (addr : s.get .X16 = Guest.ptr env.bytes.length) (key : s.get .X2 = .ofNat 64 (env.address off))
    (size : s.get .X3 = .ofNat 64 env.bytes.length)
    (hi : env.bytes.length < 512) (miss : env.bytes.lookup (env.address off) = none)
    (val : CPU.byte (s.get .X17) = b) (enough : 2000011 ≤ gas) :
    Matches (Related P) (write loc lines (rest xs) off b env (env.state w pending) (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 4
  obtain ⟨u,step,kept,eq⟩ := h.machine.step (textstep%L.pokeCommand_52 _) (j+3)
  have f := h.move (rs:=[.X3]) (Frame.refl.put (by decide)) step kept
  obtain ⟨v,hv,ev⟩ := Guest.appendByte (a:=env.address off) (b:=b) f.active
    (by simpa [get_put] using addr) (by simpa [get_put] using key) (by simp [get_put,size,BitVec.ofNat_add])
    hi (Nat.mod_lt _ (by decide)) miss (by simpa [get_put] using val) j
  rw [eq,ev,write,Guest.absent miss,ite_eq_left hi]
  exact complete hv f.source f.cursor f.ok f.input (by omega)

end GWBasic.Proofs.Text.Poke
