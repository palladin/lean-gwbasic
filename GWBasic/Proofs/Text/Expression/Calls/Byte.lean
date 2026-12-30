import GWBasic.Proofs.Text.Expression.Calls.Local
import GWBasic.Proofs.Text.Expression.Calls.Argument
import GWBasic.Proofs.Text.Expression.Coercion.Call

/-! Both bounded argument routines protect the return address during parsing and conversion. -/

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


verify_text L.byteArgument_8 .. L.byteArgument_12
verify_text L.byteArgument_24 .. L.byteArgument_24

verify_text L.positiveIndex_8 .. L.positiveIndex_8
verify_text L.positiveIndex_28 .. L.positiveIndex_28

inductive Limit where
  | byte
  | index

def Limit.enter : Limit → Int64
  | .byte => textpc%L.byteArgument
  | .index => textpc%L.positiveIndex

def Limit.exitPC : Limit → Int64
  | .byte => textpc%L.byteArgument_16
  | .index => textpc%L.positiveIndex_20

abbrev argumentFrame (st : Stack) (next : Int64) :=
  frame st (st.sp-16) [(st.sp-16,next.toUInt64.toBitVec)] 0

theorem boundedEntry (limit : Limit) (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (bl : Block.atInstruction pc s = .ok (.internal,located limit.enter
      (s.put .X30 next.toUInt64.toBitVec)))
    (space : 196608 + 256 + 128 * (args xs).length + 16 ≤ st.sp)
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t b, Top w env shadow r loc lines last dst (argumentFrame st next) n xs (limit.enter+4+4) t b ∧
      Link next.toUInt64.toBitVec ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  let t := s.put .X30 next.toUInt64.toBitVec
  have fr : Frame s t [.X30] := Frame.refl.put (by decide)
  have link : t.get .X30 = next.toUInt64.toBitVec := by simp [t,get_put]
  have sp := Space.live h
  have hi := sp.upper
  obtain ⟨a,ha,ka,xa⟩ := h.machine.step bl (gas+2) plain
  obtain ⟨b,hb,sb,kb,slot,xb⟩ := saveLink ha (sp.keep ka) (by omega) gas
    (by cases limit <;> rfl) (by cases limit <;> rfl)
    (by cases limit <;> decide +kernel) (by cases limit <;> decide +kernel)
    (by cases limit <;> decide +kernel) (by cases limit <;> decide +kernel)
  have valid : Link (t.get .X30) := ha.rep.safe.lr
  rw [link] at valid slot
  refine ⟨t,b,descend h fr hb sb ((Preserved.upper ka).trans kb) (by omega) ?_ 0 (by omega),
    valid,xa.trans xb⟩
  intro i val mem
  simp only [List.mem_singleton,Prod.mk.injEq] at mem
  obtain ⟨rfl,rfl⟩ := mem
  exact ⟨Nat.le_refl _,by omega,slot⟩

theorem boundedReturn (limit : Limit) (h : Top w env shadow r loc lines last dst (argumentFrame st next)
    n xs limit.exitPC s m)
    (valid : Link next.toUInt64.toBitVec) (hi : st.sp ≤ 262144) (lo : 16 ≤ st.sp)
    (older : ∀ i value, (i,value) ∈ st.slots → st.sp ≤ i)
    (value : s.get .X17 = BitVec.ofNat 64 a) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last dst st n xs next t u ∧ t.get .X17 = BitVec.ofNat 64 a ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have slot := (saved h (st.sp-16) next.toUInt64.toBitVec List.mem_cons_self).2.2
  obtain ⟨b,hb,sb,kb,xb⟩ := restoreLink h.machine (p := st.sp-16) (Space.live h)
    (by omega) slot valid (gas+1)
    (by cases limit <;> rfl) (by cases limit <;> rfl)
    (by cases limit <;> decide +kernel) (by cases limit <;> decide +kernel)
    (by cases limit <;> decide +kernel) (by cases limit <;> decide +kernel)
  rw [Nat.sub_add_cancel lo] at sb kb
  let t := s.put .X30 next.toUInt64.toBitVec
  have fr : Frame s t [.X30] := Frame.refl.put (by decide)
  have link : CPU.returnPC t .X30 = next := by unfold CPU.returnPC t;rw [get_put,ite_eq_left rfl]
  have ret : Block.atInstruction (limit.exitPC+4+4) t =
      .ok (.internal,located (CPU.returnPC t .X30) t) := by
    cases limit
    · exact textstep%L.byteArgument_24 t
    · exact textstep%L.positiveIndex_28 t
  obtain ⟨u,last',ku,eq⟩ := hb.step ret gas (by cases limit <;> decide +kernel)
  rw [link] at last'
  exact ⟨t,u,ascend h fr last' (sb.keep ku) (kb.trans (.upper ku)) (by omega) older,
    (fr.reg _ (by decide)).trans value,xb.trans eq⟩

end GWBasic.Proofs.Text.Expression.Calls
