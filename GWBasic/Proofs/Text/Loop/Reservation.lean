import GWBasic.Proofs.Text.Loop.Initialize
import GWBasic.Proofs.Interactive.Loop.Prepared
import GWBasic.Proofs.Text.Frames.Push

/-! During a FOR search one slot is reserved. Its exit address becomes valid only when a matching NEXT is found. -/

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


structure HeaderAt (w shadow : Spec.Workspace) (env : Runtime) (p : Spec.Cursor) (hdr : Header)
    (s : CPU.State) (i : Fin 26) (kind : NumericType) : Prop where
  room : env.stack.length < Spec.frameLimit
  ptr : s.get .X8 = .ofNat 64 (base env.stack.length)
  dest : s.get .X2 = .ofNat 64 (slot i kind)
  data : Data hdr s (base env.stack.length) i kind
  saved : Frames.Saved w shadow p s (base env.stack.length)

theorem HeaderAt.keep (h : HeaderAt w shadow env p hdr s i kind) (fr : Frame s t rs)
    (ptr : XReg.X8 ∉ rs := by decide) (dst : XReg.X2 ∉ rs := by decide) :
    HeaderAt w shadow env p hdr t i kind :=
  ⟨h.room,(fr.reg _ ptr).trans h.ptr,(fr.reg _ dst).trans h.dest,
    h.data.transfer (fun mem _ => mem.same fr.mem),
    Frames.Keep.saved (fun buf _ => buf.same fr.mem) h.saved (Nat.le_add_right _ _)⟩

structure Searching (w : Spec.Workspace) (env : Runtime) (shadow : Spec.Workspace)
    (loc : Option Nat) (lines : List Spec.Line) (pc : Int64) (s : CPU.State) (m : MachineState) :
    Prop extends Live w env shadow pc s m where
  origin : Control.Origin w shadow s loc lines
  column : s.get .X13 = .ofNat 64 env.column
  frames : Frames.Represents w shadow env.stack s 1

theorem Searching.reach {cost : Nat} (h : Searching w env shadow loc lines pc s m)
    (fr : Frame s t rs) (path : exec cost pc s = exec 0 dst t) (left : Nat)
    (curr : XReg.X9 ∉ rs := by decide) (last : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (address : XReg.X10 ∉ rs := by decide) (column : XReg.X13 ∉ rs := by decide) :
    ∃ b, Searching w env shadow loc lines dst t b ∧
      Console.cycle .terminal (left+cost) (.running none m) = Console.cycle .terminal left (.running none b) := by
  obtain ⟨b,rep,kept,same⟩ := Block.silent h.here.rep path left
  exact ⟨b,⟨h.toLive.move fr rep kept curr last,
    h.origin.keep (fr.reg _ mode) (fr.reg _ number) (fr.reg _ address),
    (fr.reg _ column).trans h.column,h.frames.same fr.mem⟩,same⟩

theorem Searching.location (h : Searching w env shadow loc lines pc s m) : Control.LocationAt s loc := by
  cases h.origin with
  | direct zero => exact .direct zero
  | stored pos _ one value => exact .stored one value (h.toLive.recordAt pos).small

theorem Searching.syntaxError (h : Searching w env shadow loc lines textpc%L.syntax s m)
    (pending : Spec.Pending) (enough : 2000000 ≤ gas) :
    Matches (Related P) (lift env (Spec.report .terminal (env.state w pending) loc .syntaxError))
      (Console.cycle .terminal gas (.running none m)) := by
  cases h.origin with
  | direct zero =>
    exact Control.signal_syntax.reportAt (d:=.syntaxError) (env.state w pending) (.inr rfl)
      h.toLive (.direct zero) env.bound h.column (by omega) zero
  | stored pos _ mode cur =>
    exact Control.Repair.correction (env.state w pending) h.toLive pos mode cur env.bound h.column enough

end GWBasic.Proofs.Text.Loop
