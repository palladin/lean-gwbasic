import GWBasic.Proofs.Text.Answer.Vector

/-! Re-establish the CPU relation when the user submits a line. Only the input buffer, status flags, X0 and the saved stack pointer change on the way to the answer branch. -/

namespace GWBasic.Proofs.Text.Answer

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


def loaded (s : CPU.State) (flag : UInt8) :=
  {s.put .X0 (CPU.widen flag) with equal := flag = 2, ge := flag = 2, signedLT := flag ≠ 2}

theorem loaded_data (data : CPU.DataRep s d) (mode : flag = 1 ∨ flag = 2) :
    CPU.DataRep (loaded s flag) (checked d flag) := by
  refine ⟨(data.put .X0 (CPU.widen flag)).vars,?_,?_,?_,?_⟩
  · intro p hi
    exact (High.other d _ _ (by decide) (by omega) (.inr (by change p.toNat + 1 ≤ 65936;omega))).trans (data.mem p hi)
  all_goals rcases mode with rfl|rfl <;> rfl

theorem submission (rep : Block.Represents s m) (ok : LineOK line) (sent : Transferred m line u) :
    CPU.DataRep (CPU.submit s line) u.data := by
  have before := (CPU.submit_represents rep.state line).data
  have keep := submit_transfers m ok
  refine ⟨fun r => ?_,?_,?_,?_,?_⟩
  · rw [sent.regs,←keep.regs];exact before.vars r
  · intro p bound
    rw [←before.mem p bound]
    by_cases outside : line.length < p.toNat
    · rw [sent.preserved _ _ outside (by omega),keep.preserved _ _ outside (by omega)]
    have fits : p.toNat < (line ++ [0]).length := by simp;omega
    simpa using (sent.input p.toNat fits).trans (keep.input p.toNat fits).symm
  · rw [sent.flags,←keep.flags];exact before.equal
  · rw [sent.flags,←keep.flags];exact before.ge
  · rw [sent.flags,←keep.flags];exact before.signedLT

def reentry (s : CPU.State) (line : List UInt8) (flag : UInt8) := loaded (CPU.submit s line) flag

theorem reentry_get (s : CPU.State) (line : List UInt8) (flag : UInt8) (reg : XReg)
    (other : reg ≠ .X0) : (reentry s line flag).get reg = s.get reg := by
  change ((CPU.submit s line).put .X0 _).get reg = _
  rw [get_put,ite_eq_right (Ne.symm other),submit_get]

theorem reentry_rep (rep : Block.Represents s m) (ok : LineOK line) (sent : Transferred m line u)
    (mode : flag = 1 ∨ flag = 2) :
    Block.Represents (located (destination flag) (reentry s line flag))
      ⟨checked u.data flag,destination flag⟩ := by
  refine ⟨⟨rfl,(loaded_data (submission rep ok sent) mode).pc _⟩,?_,?_,?_,?_,?_⟩
  · rw [ImageIndex.size]
    change addressOK codeSize (destination flag) = true
    rcases mode with rfl|rfl <;> decide +kernel
  · change addressOK _ (CPU.returnPC (reentry s line flag) .X30) = true
    rw [CPU.returnPC,reentry_get _ _ _ _ (by decide)]
    exact rep.safe.lr
  · change addressOK _ (CPU.returnPC (reentry s line flag) .X28) = true
    rw [CPU.returnPC,reentry_get _ _ _ _ (by decide)]
    exact rep.safe.link
  · exact (reentry_get _ _ _ .X25 (by decide)).trans rep.safe.base
  · change mask ((reentry s line flag).get .X27) = (reentry s line flag).get .X27
    rw [reentry_get _ _ _ _ (by decide)]
    exact rep.safe.scratch

theorem enter (rep : Block.Represents s m) (upper : m.data.regs.X26 = 65536)
    (sp : m.data.regs.SP = 262144) (slot : Zero.Mapped m.data 65936)
    (read : High.HasByte m.data 876 flag) (mode : flag = 1 ∨ flag = 2)
    (ok : LineOK line) (sent : Transferred m line u) (gas : Nat) :
    Console.cycle .terminal (gas+6) (.running none u) =
      Console.cycle .terminal gas (.running none ⟨checked u.data flag,destination flag⟩) := by
  have sz : line.length ≤ 255 := ok.bound
  apply vector sent.entry _ _ _ _ _ mode
  · rw [sent.regs]
    exact UInt64.toBitVec_inj.mp ((rep.state.data.vars .X25).trans rep.safe.base)
  · rw [sent.regs,upper]
  · rw [sent.regs,sp]
  · unfold Zero.Mapped
    rw [sent.preserved _ _ (by change line.length < 65936;omega) (by decide)]
    exact slot
  · exact (sent.preserved _ _ (by change line.length < 876;omega) (by decide)).trans read

end GWBasic.Proofs.Text.Answer
