import GWBasic.Proofs.Text.Answer.Start

/-! A numeric INPUT waits with flag 1. Its second branch reads the flag from X27 and clears it before starting the field scanner. -/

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
open Control.Path (exec more)


verify_text L.submitLine_20 .. L.submitLine_36
verify_text L.answerLine .. L.answerLine_24
verify_text L.waitForInput .. L.waitForInput_8

theorem numericWait (h : Active w env shadow loc lines textpc%L.waitForInput s m) (gas : Nat) :
    ∃ y u, Frame s y [.X0,.X27] ∧ Active w env shadow loc lines textpc%L.waitForInput_12 y u ∧
      CPU.PreservesUpper m.data u.data ∧ ∃ a, Parked y u 1 a ∧
      Console.cycle .terminal (gas+7) (.running none m) = .pure (.next (accept [] a)) := by
  let t := ((s.put .X0 876).put .X27 876).put .X0 1
  have fr : Frame s t [.X0,.X27] := by unfold t;keep_registers
  obtain ⟨a,ha,ka,ea⟩ := h.advance (rs:=[.X0]) (Frame.refl.put (by decide)) (textstep%L.waitForInput _) (gas+6)
  obtain ⟨b,hb,kb,eb⟩ := ha.advance (rs:=[.X27]) (Frame.refl.put (by decide)) (textstep%L.waitForInput_4 _) (gas+5)
  obtain ⟨c,hc,kc,ec⟩ := hb.advance (rs:=[.X0]) (Frame.refl.put (by decide)) (textstep%L.waitForInput_8 _) (gas+4)
  simp only [get_put,ite_true,show mask 876 = 876 from rfl] at hc
  refine ⟨t,c,fr,hc,ka.trans (kb.trans kc),?_⟩
  rw [ea,eb,ec]
  exact park 0 (reg:=.X27) (s:=t) hc.here.rep (by simp [t,get_put])
    (by rw [show t.get .X0 = 1 by simp [t,get_put]];rfl) (textstep%L.waitForInput_16 _) gas

private theorem restart (mode : s.read 876 = 1) :
    ∃ t, Frame (s.write 876 0) t [.X0,.X27] ∧
      exec 9 textpc%L.submitLine_20 s = exec 0 textpc%L.answerLine_16 t := by
  let a := compared (((s.put .X0 876).put .X27 876).put .X0 1) .X0 0
  let t := (((a.put .X0 876).put .X27 876).put .X0 0).write 876 0
  refine ⟨t,⟨rfl,?_⟩,?_⟩
  · intro r free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp [t,a,get_put,get_write,get_compared,Ne.symm free.1,Ne.symm free.2]
  · rw [more (textstep%L.submitLine_20 _),more (textstep%L.submitLine_24 _),
      more (textstep%L.submitLine_28 _),more (textstep%L.submitLine_32 _),more (textstep%L.submitLine_36 _)]
    simp only [get_put,ite_true,reduceCtorEq,ite_false,read_put,show mask 876 = 876 from rfl,
      mode,compared_eq,show CPU.widen 1 = 1 from rfl]
    rw [ite_eq_left (by decide),more (textstep%L.answerLine _),more (textstep%L.answerLine_4 _),
      more (textstep%L.answerLine_8 _),more (textstep%L.answerLine_12 _)]
    simp only [get_put,ite_true,reduceCtorEq,ite_false,show mask 876 = 876 from rfl]
    rfl

theorem numericAnswer (h : Live w env shadow pc s m) (park : Parked s m 1 y)
    (ok : LineOK line) (sent : Transferred y line u) (gas : Nat) :
    ∃ t a, Resumed s m line textpc%L.answerLine_16 t a ∧
      Console.cycle .terminal (gas+15) (.running none u) = Console.cycle .terminal gas (.running none a) := by
  obtain ⟨v,rep,fr,eq⟩ := submitted h park (.inl rfl) ok sent (gas+9)
  have read : (reentry v line 1).read 876 = 1 := by
    change (CPU.submit v line).read (.ofNat 64 876) = 1
    rw [submit_preserves _ ok _ (by decide) (by decide),CPU.State.read,fr.mem]
    simp [CPU.State.write]
  obtain ⟨t,ft,path⟩ := restart read
  obtain ⟨b,hb,kb,eb⟩ := Block.silent rep path gas
  have f : Frame ((CPU.submit v line).write 876 0) t [.X0,.X27] := by
    refine ⟨ft.mem,fun reg free => ?_⟩
    rw [ft.reg reg free,get_write,get_write,reentry_get _ _ _ _ (by simp at free;exact free.1),submit_get]
  exact ⟨_,_,restored h fr park.high ok sent f hb kb,eq.trans eb⟩

end GWBasic.Proofs.Text.Answer
