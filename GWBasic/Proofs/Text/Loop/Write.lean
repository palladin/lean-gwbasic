import GWBasic.Proofs.Text.Loop.Push
import GWBasic.Proofs.Text.LineInput.Save

/-! Each header value is written in packed form. Only the reserved slot or the temporary start-value field may change. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Live SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base count tagOf Parameters word)
open Entry.Store.Extended (CodeOK)
open Statement (Cursor Fragment delimiter)
open Expression (Input)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code Token spaces Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8}
  {fs : List Spec.Frame} {c : Counter} {P : Invariant}
open Entry (Writes)
open Entry.Flow.Loop (Data At arguments room span markRegs)
open Entry.Flow.Loop renaming counter → makeCounter
open Control.Stack (siteOf)
open Spec (Header)
open Expression (Path extendStep)
variable {p exit : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending}
open Control.Stack (Kept origin updateOrigin siteBounds)
open Entry.Flow.Stack (savedBytes)
open Entry.Flow.Stack.Extended (pushSize saveCursor)
open Statement (Rest)
variable {v : Value} {j : Nat} {bs : List UInt8}
open Entry.Flow.Loop (storeRegs narrowBytes)
open Entry.Flow.Assignment (name)
open Entry.Packed (Holds width)
open Entry.Scan.Extended (region)
variable {start bound stride : Value}


theorem written (h : Active w env shadow loc lines pc s m)
    (wr : Writes s t j bs rs) (area : base env.stack.length ≤ j ∧ j+bs.length ≤ 496 ∨ 880 ≤ j ∧ j+bs.length ≤ 912)
    (rep : Block.Represents (located dst t) u) (k : CPU.PreservesUpper m.data u.data)
    (curr : XReg.X9 ∉ rs := by decide) (last : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (recAddr : XReg.X10 ∉ rs := by decide) (column : XReg.X13 ∉ rs := by decide) :
    Active w env shadow loc lines dst t u := by
  refine ⟨?_,h.origin.keep (wr.reg _ mode) (wr.reg _ number) (wr.reg _ recAddr),
    (wr.reg _ column).trans h.column,?_⟩
  · rcases area with slot | temp
    · exact (Kept.write wr h.frames.fits (.inl slot)).live (env:=env) h.toLive
        (wr.reg _ curr) (wr.reg _ last) rep k
    exact (LineInput.scratch wr temp.1 temp.2).live (env:=env) h.toLive
      (wr.reg _ curr) (wr.reg _ last) rep k
  rcases area with slot | temp
  · exact ⟨h.frames.fits,wr.preserve (by omega) h.frames.size (by simp) (.inr (by omega)),
      h.frames.cells.keep (Kept.write wr h.frames.fits (.inl slot)).frames⟩
  exact h.frames.preserve (fun buf range => wr.preserve (by omega) buf (by omega) (by omega))

theorem writeAt {call : Int64} {addr : Word} (h : Active w env shadow loc lines pc s m)
    (val : Holds s v) (pos : addr = .ofNat 64 j)
    (area : base env.stack.length ≤ j ∧ j+Entry.Packed.bytes v.kind ≤ 496 ∨
      880 ≤ j ∧ j+Entry.Packed.bytes v.kind ≤ 912)
    (move : Block.atInstruction pc s = .ok (.internal,located call (s.put .X19 addr)))
    (bl : Block.atInstruction call (s.put .X19 addr) = .ok (.internal,located textpc%L.writePacked
      ((s.put .X19 addr).put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (first : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (second : call ≠ ImageIndex.pollPC := by decide +kernel)
    (cut : region.cut dst = true := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ Writes s t j (valueBytes (storageValue v)) storeRegs ∧
      Active w env shadow loc lines dst t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+82) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let a := (s.put .X19 addr).put .X30 dst.toUInt64.toBitVec
  have link : Frame s a [.X19,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have whereAt : a.get .X19 = .ofNat 64 j := by simp [a,get_put,pos]
  obtain ⟨b,one,hb,kb⟩ := Block.single h.here.rep first move
  obtain ⟨c,two,hc,kc⟩ := Block.single hb second bl
  obtain ⟨g,t,left,wr,_,run⟩ := Entry.Scan.Extended.Packed.writeValue (val.frame link) whereAt (by omega) gas
  rw [show CPU.returnPC a .X30 = dst by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]] at run
  have write := (wr.weaken (by decide : Entry.Packed.clobbered ⊆ storeRegs)).before (link.weaken (by decide))
  obtain ⟨u,rep,kept,_,eq⟩ := Block.reaches (region:=region) hc (run.trans (Block.exit cut g t))
  exact ⟨g,t,u,left,write,written h write (by rw [span];exact area) rep (kb.trans (kc.trans kept)),
    kb.trans (kc.trans kept),(Statement.internal_cycle one _).trans ((Statement.internal_cycle two _).trans eq)⟩

end GWBasic.Proofs.Text.Loop
