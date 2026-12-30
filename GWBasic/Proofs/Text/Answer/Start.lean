import GWBasic.Proofs.Text.Answer.Memory

/-! Split incoming answers at the mode check, before either answer parser reads a byte. -/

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


theorem submitted (h : Live w env shadow pc s m) (park : Parked s m flag y)
    (mode : flag = 1 ∨ flag = 2) (ok : LineOK line) (sent : Transferred y line u) (gas : Nat) :
    ∃ v, Block.Represents (located (destination flag) (reentry v line flag))
        ⟨checked u.data flag,destination flag⟩ ∧ Frame (s.write 876 flag) v [.X30] ∧
      Console.cycle .terminal (gas+6) (.running none u) =
        Console.cycle .terminal gas (.running none ⟨checked u.data flag,destination flag⟩) := by
  obtain ⟨v,rep,fr⟩ := park.state
  have slot : Zero.Mapped y.data 65936 :=
    ⟨_,(park.high.memory _ _ (by decide) (by decide)).trans h.here.slot⟩
  exact ⟨v,reentry_rep rep ok sent mode,fr,enter rep (park.high.base.trans h.here.base)
    (park.high.stack.trans h.here.stack) slot park.read mode ok sent gas⟩

private theorem clear (base : d.regs.X25 = 0) (slot : High.Mapped d 876) :
    Machine.cpu code.labels ⟨d,textpc%L.lineAnswer⟩ (opcode textpc%L.lineAnswer) =
      .ok ⟨Machine.transfer d 876 0,textpc%L.lineAnswer_4⟩ := by
  change Kraken.Effects.run 0 (d.store (.ofInt 64 ((d.regs.X25.toBitVec.take 64).signed + 876))
    (w := .W8) (0 : BitVec 8) (fun u => .done ⟨u,textpc%L.lineAnswer_4⟩)) = _
  rw [base]
  exact High.putByte slot (v:=0) (b:=0) rfl (fun u => .done ⟨u,textpc%L.lineAnswer_4⟩)

theorem lineAnswer (h : Live w env shadow pc s m) (park : Parked s m 2 y)
    (ok : LineOK line) (sent : Transferred y line u) (gas : Nat) :
    ∃ t a, Resumed s m line textpc%L.lineAnswer_4 t a ∧
      Console.cycle .terminal (gas+7) (.running none u) = Console.cycle .terminal gas (.running none a) := by
  obtain ⟨v,rep,fr,eq⟩ := submitted h park (.inr rfl) ok sent (gas+1)
  let d := checked u.data 2
  let z := reentry v line 2
  have data : CPU.DataRep z d := rep.state.data.pc z.pc
  have base : d.regs.X25 = 0 := UInt64.toBitVec_inj.mp ((data.vars .X25).trans rep.safe.base)
  have run := clear base ⟨_,data.mem _ (by decide)⟩
  have atLine : Block.Represents (located textpc%L.lineAnswer z) ⟨d,textpc%L.lineAnswer⟩ := rep
  have after := Zero.represents (dst:=textpc%L.lineAnswer_4) atLine (data.write 876 0) rfl
  have saved : Frame ((CPU.submit v line).write 876 0) (z.write 876 0) [.X0,.X27] := by
    refine ⟨rfl,fun r h => ?_⟩
    rw [get_write,get_write,show z.get r = ((CPU.submit v line).put .X0 2).get r from rfl,
      get_put,ite_eq_right (by simp at h;exact Ne.symm h.1)]
  exact ⟨_,_,restored h fr park.high ok sent saved after (Heap.upper (p:=876) (bs:=[0]) d (by decide)),
    eq.trans (Zero.internal gas atLine run)⟩

end GWBasic.Proofs.Text.Answer
