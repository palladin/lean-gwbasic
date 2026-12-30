import GWBasic.Proofs.Text.Poke.Finish

/-! A full guest table still accepts writes to existing addresses. -/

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


open Interactive.Entry (compared compared_ge get_compared)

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
