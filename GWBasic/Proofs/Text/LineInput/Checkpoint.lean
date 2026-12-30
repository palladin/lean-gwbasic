import GWBasic.Proofs.Text.LineInput.String
import GWBasic.Proofs.Text.Answer.Start
import GWBasic.Proofs.Text.Frames.Restore
import GWBasic.Proofs.Text.Terminal.Word

/-! A suspended statement keeps a compact cursor at byte 890. This cursor may point to a trailing syntax error, as well as a valid statement delimiter. -/

namespace GWBasic.Proofs.Text.LineInput

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
open Interactive.Entry (Writes get_write read_put)
open Expression.Temps (At)
variable {line : List UInt8} {flag : UInt8} {v : CPU.State} {y : MachineState}
open ImageIndex (code poll linked)
open Expression.Symbols
open Interactive.Entry.Flow (packed head size splitArgs split_spaces space_free)
open Expression (args rest budget)
open Evaluation (Focus)
open Spec.Session (perform lift)
open Spec (Symbol Binding)
open Interactive.Entry.Store.Extended (CodeOK)
variable {sym : Symbol} {ix : List Nat} {row : Binding} {pos addr : Nat} {prompt : String}
open Entry.Flow.Assignment (regs)
open Entry (byte_widen)
open Entry.Flow.Stack (savedBytes)
open Entry.Flow renaming address → positionOf
open Answer (Resumed Parked)


structure Checkpoint (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (xs : Code) (s : CPU.State) : Prop where
  ok : CodeOK r.encoded.body
  input : Input r xs
  atSite : ∃ addr, Frames.Site w shadow r s loc lines last addr ∧
    bytesAt s 890 (savedBytes (positionOf last xs) addr (loc.getD 0))

theorem Checkpoint.keep (h : Checkpoint w shadow r loc lines last xs s) (k : Frames.Keep s t 896) :
    Checkpoint w shadow r loc lines last xs t := by
  obtain ⟨addr,site,mem⟩ := h.atSite
  exact ⟨h.ok,h.input,addr,k.site site,k mem (.inl ⟨by decide,by change 890+6 ≤ 896;decide⟩)⟩

theorem Checkpoint.same (h : Checkpoint w shadow r loc lines last xs s) (mem : t.mem = s.mem) :
    Checkpoint w shadow r loc lines last xs t := h.keep fun buf _ => buf.same mem

theorem reenter (h : Active w env shadow loc lines pc s m) (res : Resumed s m line dst t u)
    (ch : Checkpoint w shadow r loc lines last xs s) (count : Count m.data n) (slot : HasWord m.data 66024 pos) :
    Active w env shadow loc lines dst t u ∧ Checkpoint w shadow r loc lines last xs t ∧
      Count u.data n ∧ HasWord u.data 66024 pos := by
  refine ⟨⟨res.live h.toLive,h.origin.keep (res.regs _ (by decide)) (res.regs _ (by decide)) (res.regs _ (by decide)),
    (res.regs _ (by decide)).trans h.column,res.frames h.frames⟩,ch.keep ?_,?_,?_⟩
  · intro j bs buf range
    exact res.keeps buf (by omega) (by omega)
  · exact (res.here.memory.high _ _ (by decide) (by decide) (by decide)).trans count
  · exact (res.here.memory.high _ _ (by decide) (by decide) (by decide)).trans slot

verify_text L.lineAnswer_8 .. L.lineAnswer_12

theorem target (h : Active w env shadow loc lines textpc%L.lineAnswer_4 s m)
    (slot : HasWord m.data 66024 pos) (gas : Nat) :
    ∃ t u, Frame s t [.X19,.X20] ∧ Active w env shadow loc lines textpc%L.lineByte t u ∧
      t.get .X19 = .ofNat 64 pos ∧ t.get .X20 = 0 ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,ha,ka,ea⟩ := Terminal.loadWord h .X19 488 (i:=pos) slot (gas+2)
  obtain ⟨b,hb,kb,eb⟩ := ha.advance (rs:=[.X19]) (Frame.refl.put (by decide)) (textstep%L.lineAnswer_8 _) (gas+1)
  have zero : (s.put .X19 (.ofNat 64 pos)).get .X25 = 0#64 := ha.here.rep.safe.base
  rw [zero,BitVec.zero_add,BitVec.shiftLeft_zero,get_put,ite_eq_left rfl] at hb
  obtain ⟨c,hc,kc,ec⟩ := hb.advance (rs:=[.X20]) (Frame.refl.put (by decide)) (textstep%L.lineAnswer_12 _) gas
  exact ⟨_,_,by keep_registers,hc,by simp [get_put],by simp [get_put],ka.trans (kb.trans kc),ea.trans (eb.trans ec)⟩

end GWBasic.Proofs.Text.LineInput
