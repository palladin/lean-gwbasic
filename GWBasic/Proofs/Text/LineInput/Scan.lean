import GWBasic.Proofs.Text.LineInput.Source

/-! The prompt scanner advances X4 without changing X1. A zero before the closing quote branches to the syntax diagnostic. -/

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
open Entry.Flow.Stack.Extended (region saveCursor)
open Control.Stack (siteOf siteBounds buffer origin updateOrigin Kept)
open Entry (encoded output_match)
open Expression (Caller)
open Evaluation (focus)
open Statement (normalized handler body Command)
open Record (unpack)
variable {raw tail zs : Code}
open Expression.Literal (quote Span charBytes)
open Expression (trimmed sameRest)
open Expression.Temps (skipCost)
open Evaluation (bound skipBound skipNext)
open Entry.Flow (begins)
variable {cs : List Char} {closed : Bool}
open Expression (PointerAt)
open Expression.Literal (ending)
open Interactive.Entry.Store (printable_byte)
open Control.Path (nextRegs)


verify_text L.promptByte .. L.promptByte
verify_text L.promptByte_12 .. L.promptByte_16

abbrev scanRegs : List XReg := [.X0,.X4]

theorem scanByte (h : At n textpc%L.promptByte_4 s m) (cur : PointerAt last bs s) (gas : Nat) :
    ∃ t u, Frame s t [.X0] ∧ At n (if bs.headD 0 = 0 then textpc%L.syntax else textpc%L.promptByte_12) t u ∧
      t.get .X0 = CPU.widen (bs.headD 0) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have addr : s.get .X25 + s.get .X4 = .ofNat 64 (last-bs.length) := by
    rw [show s.get .X25 = 0#64 from h.rep.safe.base,BitVec.zero_add,cur.ptr]
  have first : s.read (.ofNat 64 (last-bs.length)) = bs.headD 0 := by
    cases bs <;> exact (bytesAt.cons.mp cur.data).1
  obtain ⟨a,ha,ka,ea⟩ := lowLoad (reg:=.X0) h addr (by have := cur.fits;omega) first (gas+1)
  obtain ⟨u,hu,ku,eu⟩ := ha.branch false .X0 "syntax" textpc%L.syntax gas
  have test : Control.ZeroBranch.take false ((s.put .X0 (CPU.widen (bs.headD 0))).get .X0) = true ↔ bs.headD 0 = 0 := by
    rw [get_put,ite_eq_left rfl]
    exact (by decide +kernel : ∀ b : UInt8, Control.ZeroBranch.take false (CPU.widen b) = true ↔ b = 0) _
  simp only [test] at hu
  exact ⟨_,_,Frame.refl.put (by decide),hu,by simp [get_put],ka.trans ku,ea.trans eu⟩

theorem quoteTest (h : At n textpc%L.promptByte_12 s m) (byte : s.get .X0 = CPU.widen b) (gas : Nat) :
    ∃ t u, Frame s t [] ∧ At n (if b = 34 then textpc%L.lineSuffix else textpc%L.promptByte) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let c := compared s .X0 34
  obtain ⟨a,ha,ka,ea⟩ := h.step (textstep%L.promptByte_12 _) (gas+1)
  obtain ⟨u,hu,ku,eu⟩ := ha.step (textstep%L.promptByte_16 c) gas
  have test : (!c.equal) = true ↔ b ≠ 34 := by
    rw [compared_eq,byte]
    exact (by decide +kernel : ∀ b : UInt8, (!(CPU.widen b == 34)) = true ↔ b ≠ 34) _
  simp only [test,ite_not] at hu
  exact ⟨_,_,Frame.refl.cmp,hu,ka.trans ku,ea.trans eu⟩

theorem scanStep (h : At n textpc%L.promptByte s m) (cur : PointerAt last (b::bs) s) (gas : Nat) :
    ∃ t u, Frame s t [.X4] ∧ At n textpc%L.promptByte_4 t u ∧ PointerAt last bs t ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨u,hu,ku,eu⟩ := h.step (textstep%L.promptByte _) gas
  have len := cur.size
  rw [List.length_cons] at len
  have plus : last - (b::bs).length + 1 = last - bs.length := by rw [List.length_cons];omega
  exact ⟨_,_,Frame.refl.put (by decide),hu,⟨cur.fits,by omega,by rw [←plus];exact (bytesAt.cons.mp cur.data).2.same rfl,
    by rw [get_put,ite_eq_left rfl,cur.ptr,←plus,BitVec.ofNat_add];rfl⟩,ku,eu⟩

end GWBasic.Proofs.Text.LineInput
