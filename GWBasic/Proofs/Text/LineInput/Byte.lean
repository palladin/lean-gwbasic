import GWBasic.Proofs.Text.Assignment.Copy
import GWBasic.Proofs.Text.Assignment.Start
import GWBasic.Proofs.Text.Expression.Symbols.Load

/-! The bounded LINE INPUT copy reads page zero and stores the first character at offset one of the selected string. -/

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


verify_text L.lineByte_8 .. L.lineByte_8
verify_text L.lineByte_16 .. L.lineByte_20

def readPC (i : Nat) : Int64 := if i < 255 then textpc%L.lineByte else textpc%L.lineReady

theorem read (h : At n textpc%L.lineByte s m) (idx : s.get .X20 = .ofNat 64 i)
    (lt : i < 255) (byte : s.read (.ofNat 64 i) = b) (gas : Nat) :
    ∃ a, At n (if b = 0 then textpc%L.lineReady else textpc%L.lineByte_8) (s.put .X0 (CPU.widen b)) a ∧
      CPU.PreservesUpper m.data a.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none a) := by
  have addr : s.get .X25 + s.get .X20 = .ofNat 64 i := by
    rw [show s.get .X25 = 0#64 from h.rep.safe.base,BitVec.zero_add,idx]
  obtain ⟨a,ha,ka,ea⟩ := lowLoad (reg:=.X0) h addr (by omega) byte (gas+1)
  obtain ⟨c,hc,kc,ec⟩ := ha.branch false .X0 "lineReady" textpc%L.lineReady gas
  have test : Control.ZeroBranch.take false ((s.put .X0 (CPU.widen b)).get .X0) = true ↔ b = 0 := by
    rw [get_put,ite_eq_left rfl]
    exact (by decide +kernel : ∀ b : UInt8, Control.ZeroBranch.take false (CPU.widen b) = true ↔ b = 0) b
  simp only [test] at hc
  exact ⟨_,hc,ka.trans kc,ea.trans ec⟩

theorem write (h : At n textpc%L.lineByte_8 s m)
    (dst : s.get .X19 = .ofNat 64 pos) (idx : s.get .X20 = .ofNat 64 i)
    (lt : i < 255) (fit : pos+256 ≤ 65536) (byte : CPU.byte (s.get .X0) = b) (gas : Nat) :
    ∃ t u, Writes s t (pos+1+i) [b] regs ∧ At n (readPC (i+1)) t u ∧
      t.get .X19 = .ofNat 64 pos ∧ t.get .X20 = .ofNat 64 (i+1) ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let q := s.put .X20 (s.get .X20 + 1)
  have f : Frame s q [.X20] := Frame.refl.put (by decide)
  have ptr := (f.reg _ (by decide : XReg.X19 ∉ [XReg.X20])).trans dst
  have index : q.get .X20 = .ofNat 64 (i+1) := by rw [get_put,ite_eq_left rfl,idx,BitVec.ofNat_add];rfl
  have addr : q.get .X19 + q.get .X20 = .ofNat 64 (pos+1+i) := by
    rw [ptr,index,show pos+1+i = pos+(i+1) by omega,←BitVec.ofNat_add]
  obtain ⟨a,ha,ka,ea⟩ := h.step (textstep%L.lineByte_8 _) (gas+3)
  obtain ⟨c,hc,kc,ec⟩ := Heap.indexed (reg:=.X0) (b:=b) ha addr (by omega) (by rw [f.reg _ (by decide),byte]) (gas+2)
  let r := q.write (.ofNat 64 (pos+1+i)) b
  obtain ⟨d,hd,kd,ed⟩ := hc.step (textstep%L.lineByte_16 r) (gas+1)
  obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.lineByte_20 (compared r .X20 255)) gas
  have test : (!(compared r .X20 255).ge) = true ↔ i+1 < 255 := by
    rw [compared_ge,show r.get .X20 = .ofNat 64 (i+1) from index]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.le_def,BitVec.toNat_ofNat]
    change (¬ 255 ≤ (i+1)%2^64) ↔ _
    omega
  simp only [test] at he
  exact ⟨_,_,((Writes.byte b).before (f.weaken (by decide : [XReg.X20] ⊆ regs))).after Frame.refl.cmp,
    he,ptr,index,ka.trans (kc.trans (kd.trans ke)),ea.trans (ec.trans (ed.trans ee))⟩

end GWBasic.Proofs.Text.LineInput
