import GWBasic.Proofs.Text.Frames.Pop
import GWBasic.Proofs.Text.Loop.Position
import GWBasic.Proofs.Text.Conditional.Source
import GWBasic.Proofs.Interactive.Loop.Fetch

/-! Dropping a loop frame changes the stack depth byte. The cursor and its source buffer survive. -/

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

theorem pop (h : Active w env shadow loc lines pc s m) (stack : env.stack = .loop c::fs)
    (ptr : s.get .X8 = .ofNat 64 (base fs.length))
    (src : SourceAt w shadow r s loc lines stop) (suf : List.IsSuffix xs r.encoded.body)
    (cur : Cursor stop (packed xs) s)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.dropFrame
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Active w {env with stack:=fs} shadow loc lines dst t u ∧
      SourceAt w shadow r t loc lines stop ∧ Cursor stop (packed xs) t ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨_,site,_⟩ := Control.Stack.siteOf src
  have lo := (Control.Stack.buffer (env:=env) h.toLive site suf).1
  obtain ⟨t,u,out,wr,_,_,run⟩ := Control.Stack.pop h stack ptr bl gas ordinary
  refine ⟨t,u,out,?_,⟨cur.fits,cur.size,wr.preserve (by simp) cur.data ?_ ?_,
    (wr.reg _ (by decide)).trans cur.ptr,(wr.reg _ (by decide)).trans cur.head⟩,run⟩
  · cases src with
    | direct buf =>
      have := Statement.code_bound r.origin
      exact .direct (wr.preserve (by simp) buf (by simp;omega) (by simp))
    | stored p a b d =>
      exact .stored p ((wr.reg _ (by decide)).trans a) ((wr.reg _ (by decide)).trans b)
        ((wr.reg _ (by decide)).trans d)
  · have := cur.fits
    have := cur.size
    rw [List.length_append,List.length_singleton]
    omega
  · exact .inr (by rw [List.length_singleton];omega)

end GWBasic.Proofs.Text.Loop
