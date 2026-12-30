import GWBasic.Proofs.Text.Segment.Source

/-! Commit the segment before testing for a trailing syntax error. -/

namespace GWBasic.Proofs.Text.Segment

open Evaluation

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

variable {seg : Option Nat} {e : MachineData}
open ImageIndex (opcode)


verify_text L.defCommand .. L.defCommand_20
verify_text L.defCommand_28 .. L.readSegment_12
verify_text L.readSegment_20 .. L.readSegment_20

theorem finish (h : Focus w env shadow r loc lines last n xs (site seg) s m)
    (arg : seg.isSome → s.get .X17 = value seg) (bound : seg.getD 4096 < 65536)
    (enough : 2000008 ≤ gas) :
    Matches (Related P) (Evaluation.finish loc lines (rest xs) (set seg env) (env.state w pending) (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨t,h',eq⟩ := update h.active arg bound (j+1)
  have jump : Block.atInstruction (next seg) s = .ok (.internal,located textpc%L.afterStatement s) := by
    cases seg
    · exact textstep%L.defCommand_28 s
    · exact textstep%L.readSegment_20 s
  obtain ⟨b,ha,_,eq'⟩ := h'.advance (rs:=[]) .refl jump j (by cases seg <;> simp only [next,Option.isSome] <;> decide +kernel)
  rw [eq,eq']
  exact finishStatement h.ok h.input.toTail h.input.aligned h.source ha h.cursor pending (by omega)

theorem read (h : Focus w env shadow r loc lines last n xs textpc%L.readSegment_4 s m)
    (trim : spaces raw = args xs) (enough : budget {} xs+67 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.read w raw) (assign loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  apply Evaluation.atom h pending _ trim (dst:=textpc%L.readSegment_8) (textstep%L.readSegment_4 _) enough
  intro e ys t u k v g used top result pay
  rw [←used.next]
  dsimp only [assign]
  apply Coercion.wordCall Control.Repair.correction pending _ top result.result
    (next:=textpc%L.readSegment_12) (textstep%L.readSegment_8 _) (need:=2000009)
    (by unfold budget at pay;omega) (by decide)
  intro a b z i ready val low
  obtain ⟨j,rfl⟩ := splitGas i 1
  obtain ⟨b',at',kept,eq⟩ := ready.machine.step (textstep%L.readSegment_12 _) j
  have f := (focus ready).move (rs:=[.X17]) (Frame.refl.put (by decide)) at' kept
  rw [eq]
  simp only [Binary.Logic.integer]
  apply finish (seg:=some z.toUInt16.toNat) f _ z.toUInt16.toNat_lt (by omega)
  intro _
  simp [get_put,val,value,BitVec.ofNat_add]

end GWBasic.Proofs.Text.Segment
