import GWBasic.Proofs.Text.Guest.Commit
import GWBasic.Proofs.Text.Guest.Find
import GWBasic.Proofs.Text.Evaluation.End

namespace GWBasic.Proofs.Text.Poke

open Expression
open Core AArch64 Interactive
open Control (Active SourceAt)
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineState XReg)
open Interactive.Entry.Flow (packed size)
open Statement (Fragment body Cursor)
open Spec (Code Datum)
open Interactive.Entry.Store.Extended (CodeOK)
open Spec.Session (lift)
open Control.Reference (keep)
open Evaluation
open Guest (Lookup)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment} {xs : Code} {P : Invariant}
  {last : Nat} {a n : Nat} {v : Datum} {pending : Spec.Pending} {b : UInt8} {rs : List XReg}
  {off : Nat} {tail : Code}

/-! POKE changes guest memory before checking for trailing input. -/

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

/-! A full guest table still accepts writes to existing addresses. -/

open Interactive.Entry (compared compared_ge)

theorem missing (h : Focus w env shadow r loc lines last n xs textpc%L.pokeCommand_44 s m)
    (addr : s.get .X16 = Guest.ptr env.bytes.length) (key : s.get .X2 = .ofNat 64 (env.address off))
    (size : s.get .X3 = .ofNat 64 env.bytes.length)
    (miss : env.bytes.lookup (env.address off) = none)
    (val : CPU.byte (s.get .X17) = b) (enough : 2000013 ≤ gas) :
    Matches (Related P) (write loc lines (rest xs) off b env (env.state w pending) (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.pokeCommand_44 s) (j+1)
  obtain ⟨u,hu,ku,eu⟩ := ha.step (textstep%L.pokeCommand_48 _) j
  have full : (compared s .X3 512).ge = true ↔ 512 ≤ env.bytes.length := by
    rw [compared_ge,size,decide_eq_true_eq,BitVec.le_def,BitVec.toNat_ofNat]
    have := h.active.saved.persistent.guest.length
    change 512 ≤ _ ↔ _
    omega
  rw [ea,eu]
  by_cases lt : env.bytes.length < 512
  · rw [ite_eq_right (mt full.mp (by omega))] at hu
    exact append (h.move (rs:=[]) Frame.refl.cmp hu (ka.trans ku)) addr key size lt miss val (by omega)
  rw [ite_eq_left (full.mpr (by omega))] at hu
  rw [write,Guest.absent miss,ite_eq_right lt]
  exact (h.move (rs:=[]) Frame.refl.cmp hu (ka.trans ku)).active.fail
    Control.Repair.correction .memory pending (by omega)

theorem select (h : Focus w env shadow r loc lines last n xs textpc%L.pokeCommand_40 s m)
    (found : Lookup env off s m.data) (val : CPU.byte (s.get .X17) = b)
    (enough : 2000014 ≤ gas) :
    Matches (Related P) (write loc lines (rest xs) off b env (env.state w pending) (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 1
  obtain ⟨t,ht,kt,et⟩ := h.machine.step (textstep%L.pokeCommand_40 _) j
  rw [et]
  have result := found.value
  generalize ans : env.bytes.lookup (env.address off) = old at result
  cases result with
  | none zero addr =>
    rw [zero,ite_eq_right (by decide)] at ht
    exact missing (h.move (rs:=[]) .refl ht kt) addr found.address found.count ans val (by omega)
  | @some old i hi nz addr slot =>
    rw [ite_eq_left (by simpa using nz)] at ht
    have cur := h.move (rs:=[]) .refl ht kt
    obtain ⟨l,rfl⟩ := splitGas j 1
    have small := Nat.lt_of_lt_of_le hi h.active.saved.persistent.guest.length
    obtain ⟨u,ready,eq⟩ := Guest.replaceByte cur.active addr hi val (slot.keep small kt) l
    have lt : (Guest.erase (env.address off) env.bytes).length < env.bytes.length := by
      obtain ⟨left,right,mem,_⟩ := List.lookup_eq_some_iff.mp ans
      exact List.length_filter_lt_length_iff_exists.mpr ⟨(env.address off,old),by rw [mem];simp,by simp⟩
    rw [write,ite_eq_left (Nat.lt_of_lt_of_le lt h.active.saved.persistent.guest.length),eq]
    exact complete ready cur.source cur.cursor cur.ok cur.input (by omega)

end GWBasic.Proofs.Text.Poke
