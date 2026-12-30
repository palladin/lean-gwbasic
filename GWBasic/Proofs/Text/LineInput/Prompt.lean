import GWBasic.Proofs.Text.LineInput.Save

/-! The optional prompt is a slice of the original statement. Recover its bytes after evaluating array indices, then verify the device_put call and return for each byte. -/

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


inductive Prompt (r : Fragment) (last : Nat) : Word → String → Prop where
  | none : Prompt r last 0 ""
  | quoted {zs tail msg : _} (suffix : List.IsSuffix zs r.encoded.body)
      (bytes : packed zs = 34 :: (encoded msg ++ 34 :: tail))
      (clear : 34 ∉ encoded msg) :
      Prompt r last (.ofNat 64 (positionOf last zs)) msg

def again : Block.Region where
  cut pc := pc == textpc%L.linePrompt

verify_text L.linePrompt .. L.linePrompt
verify_text L.linePrompt_8 .. L.linePrompt_20

theorem emit (h : Active w env shadow loc lines textpc%L.linePrompt_16 s m)
    (byte : CPU.byte (s.get .X0) = b) (gas : Nat) :
    ∃ t u, Frame s t [.X30] ∧ Active w env shadow loc lines textpc%L.linePrompt t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = output [b] (Console.cycle .terminal gas (.running none u)) := by
  let t := s.put .X30 textpc%L.linePrompt_20
  have fr : Frame s t [.X30] := Frame.refl.put (by decide)
  have link : CPU.returnPC t .X30 = textpc%L.linePrompt_20 := by simp [t,CPU.returnPC,get_put];rfl
  have path : Block.exec again (gas+3) textpc%L.linePrompt_16 s =
      output [b] (Block.stop gas (located textpc%L.linePrompt t)) := by
    rw [Block.more (textstep%L.linePrompt_16 s) (by decide +kernel) (fun _ _ => rfl)]
    rw [Block.put t _ (by decide +kernel),link,fr.reg _ (by decide),byte]
    rw [Block.more (textstep%L.linePrompt_20 t) (by decide +kernel) (fun _ _ => rfl)]
    rw [Block.exit (by decide +kernel : again.cut textpc%L.linePrompt = true)]
    rfl
  obtain ⟨u,rep,high,_,eq⟩ := Block.emits h.here.rep path
  exact ⟨t,u,fr,h.keep fr (h.toLive.move fr rep high),high,eq⟩

theorem fetch (h : Active w env shadow loc lines textpc%L.linePrompt s m)
    (count : Count m.data n) (ptr : s.get .X2 = .ofNat 64 i) (fit : i+1 < 65536)
    (byte : s.read (.ofNat 64 (i+1)) = b) (gas : Nat) :
    ∃ t u, Frame s t [.X2,.X0] ∧ Active w env shadow loc lines
      (if b = 34 then textpc%L.lineWait else textpc%L.linePrompt_16) t u ∧
      t.get .X2 = .ofNat 64 (i+1) ∧ CPU.byte (t.get .X0) = b ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let a := s.put .X2 (s.get .X2 + 1)
  have fa : Frame s a [.X2] := Frame.refl.put (by decide)
  have idx : a.get .X2 = .ofNat 64 (i+1) := by rw [get_put,ite_eq_left rfl,ptr,BitVec.ofNat_add];rfl
  have init : At n textpc%L.linePrompt s m := ⟨h.here.rep,Expression.Temps.Area.live h count⟩
  obtain ⟨v,hv,kv,ev⟩ := init.step (textstep%L.linePrompt s) (gas+3)
  have addr : a.get .X25 + a.get .X2 = .ofNat 64 (i+1) := by
    rw [show a.get .X25 = 0#64 from hv.rep.safe.base,BitVec.zero_add,idx]
  obtain ⟨c,hc,kc,ec⟩ := lowLoad (reg:=.X0) hv addr fit byte (gas+2)
  let q := a.put .X0 (CPU.widen b)
  let t := compared q .X0 34
  have fr : Frame s t [.X2,.X0] := ((fa.weaken (by decide)).put (by decide)).cmp
  obtain ⟨d,hd,kd,ed⟩ := hc.step (textstep%L.linePrompt_8 q) (gas+1)
  obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.linePrompt_12 t) gas
  have test : t.equal = true ↔ b = 34 := by
    rw [compared_eq,get_put,ite_eq_left rfl]
    exact (by decide +kernel : ∀ b : UInt8, (CPU.widen b == 34) = true ↔ b = 34) _
  simp only [test] at he
  have high := kv.trans (kc.trans (kd.trans ke))
  exact ⟨t,e,fr,h.keep fr (h.toLive.move fr he.rep high),
    by simp [t,q,get_compared,get_put];exact idx,by simp [t,q,get_compared,get_put,byte_widen],high,
    ev.trans (ec.trans (ed.trans ee))⟩

end GWBasic.Proofs.Text.LineInput
