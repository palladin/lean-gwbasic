import GWBasic.Proofs.Text.Expression.Correct
import GWBasic.Proofs.Text.Control.Marker

/-! A statement cursor between expressions. Temporary slots are counted across consecutive arguments. -/

namespace GWBasic.Proofs.Text.Evaluation

open Expression
open Core AArch64 Interactive
open Control (Active Tail Tokens SourceAt)
open Interactive.Entry (Frame located leading splitGas)
open Kraken.AArch64 (MachineState XReg)
open Interactive.Entry.Flow (packed)
open Statement (Fragment body Cursor)
open Spec (Code Token spaces)
open Interactive.Entry.Store.Extended (CodeOK)
open Temps (At Count Kept skipCost)
open Control.Reference (keep)
open Control.Path (nextRegs)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs : Code} {last : Nat} {a n : Nat} {c : Char} {b : UInt8} {rs : List XReg}

/-- The current source position and its machine cursor. The stack pointer
distinguishes ordinary evaluation from a live PRINT USING format frame. -/
structure FocusAt (sp : Nat) (w : Spec.Workspace) (env : Runtime) (shadow : Spec.Workspace)
    (r : Fragment) (loc : Option Nat) (lines : List Spec.Line) (last n : Nat)
    (xs : Code) (pc : Int64) (s : CPU.State) (m : MachineState) : Prop where
  ok : CodeOK r.encoded.body
  input : Input r xs
  source : SourceAt w shadow r s loc lines last
  active : Active w env shadow loc lines pc s m sp
  cursor : Cursor last (packed xs) s
  counter : Count m.data n
  capacity : n + (args xs).length ≤ 255

abbrev Focus := FocusAt 262144

theorem focus {st : Stack} (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (sp : st.sp = 262144 := by rfl) :
    Focus w env shadow r loc lines last n xs pc s m :=
  ⟨h.ok,h.input,h.source,by rw [←sp];exact h.active,h.cursor,h.counter,h.capacity⟩

theorem skipLimit (tail : List.IsSuffix xs r.encoded.body) : skipCost xs ≤ 6382 := by
  obtain ⟨pre,eq⟩ := tail.trans r.suffix
  have fit := Statement.code_bound r.origin
  rw [Statement.code,←eq,List.flatMap_append,List.length_append] at fit
  have le : leading (packed xs) ≤ (xs.flatMap tokenBytes).length := Interactive.Entry.leading_le _
  unfold skipCost
  omega

theorem skipBound (tail : Tail r xs) : skipCost xs ≤ 6382 := skipLimit tail.suffix

theorem skipNext {x : Token} (tail : Tail r (x :: xs)) : skipCost xs ≤ 6382 :=
  skipLimit ((show List.IsSuffix xs (x::xs) from ⟨[x],rfl⟩).trans tail.suffix)

namespace FocusAt

variable {sp : Nat}

theorem machine (h : FocusAt sp w env shadow r loc lines last n xs pc s m) : At n pc s m :=
  ⟨h.active.here.rep,Temps.Area.live h.active h.counter⟩

abbrev cursorRegs : List XReg := [.X1, .X4, .X9, .X10, .X11, .X12, .X24]
abbrev columnRegs : List XReg := .X13 :: cursorRegs

theorem update
    (h : FocusAt sp w env shadow r loc lines last n xs pc s m)
    (fr : Frame s t rs) (after : At n dst t u) (kept : CPU.PreservesUpper m.data u.data)
    (col : Nat) (bound : col ≤ 80) (pos : t.get .X13 = .ofNat 64 col)
    (save : ∀ r ∈ cursorRegs, r ∉ rs := by decide) :
    FocusAt sp w (env.move col bound) shadow r loc lines last n xs dst t u := by
  have live := h.active.move fr after.rep kept (save _ (by decide)) (save _ (by decide))
  exact ⟨h.ok,h.input,h.source.keep fr (save _ (by decide)) (save _ (by decide)) (save _ (by decide)),
    ⟨live,h.active.origin.keep (fr.reg _ (save _ (by decide))) (fr.reg _ (save _ (by decide)))
      (fr.reg _ (save _ (by decide))),pos,h.active.frames.same fr.mem⟩,
    keep h.cursor fr (save _ (by decide)) (save _ (by decide)),after.area.count,h.capacity⟩

theorem move (h : FocusAt sp w env shadow r loc lines last n xs pc s m)
    (fr : Frame s t rs) (after : At n dst t u) (kept : CPU.PreservesUpper m.data u.data)
    (save : ∀ r ∈ columnRegs, r ∉ rs := by decide) :
    FocusAt sp w env shadow r loc lines last n xs dst t u :=
  h.update fr after kept env.column env.bound
    ((fr.reg _ (save _ (by decide))).trans h.active.column)
    (fun r hr => save r (List.mem_cons_of_mem _ hr))

theorem next (h : FocusAt sp w env shadow r loc lines last n (.char c::xs) pc s m)
    (input : Input r (spaces xs)) (used : Consumed (.char c::xs) (spaces xs))
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar (s.put .X30 dst.toUInt64.toBitVec)))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Frame s t nextRegs ∧ CPU.PreservesUpper m.data u.data ∧
      FocusAt sp w env shadow r loc lines last n (spaces xs) dst t u ∧
      Console.cycle .terminal (gas+skipCost xs) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨t,u,fr,last',cur,kept,eq⟩ := h.machine.next h.input.toTail.toTokens.tail
    (b:=c.toNat.toUInt8) h.cursor bl gas plain
  exact ⟨t,u,fr,kept,⟨h.ok,input,h.source.keep fr,(Kept.upper (n:=n) kept).active fr h.active last',
    cur,last'.area.count,by have := h.capacity;have := used.shorter;omega⟩,eq⟩

end FocusAt

namespace Focus

theorem machine (h : Focus w env shadow r loc lines last n xs pc s m) : At n pc s m :=
  FocusAt.machine h

theorem move (h : Focus w env shadow r loc lines last n xs pc s m)
    (fr : Frame s t rs) (after : At n dst t u) (kept : CPU.PreservesUpper m.data u.data)
    (save : ∀ r ∈ FocusAt.columnRegs, r ∉ rs := by decide) :
    Focus w env shadow r loc lines last n xs dst t u :=
  FocusAt.move h fr after kept save

theorem update
    (h : Focus w env shadow r loc lines last n xs pc s m)
    (fr : Frame s t rs) (after : At n dst t u) (kept : CPU.PreservesUpper m.data u.data)
    (col : Nat) (bound : col ≤ 80) (pos : t.get .X13 = .ofNat 64 col)
    (save : ∀ r ∈ FocusAt.cursorRegs, r ∉ rs := by decide) :
    Focus w (env.move col bound) shadow r loc lines last n xs dst t u :=
  FocusAt.update h fr after kept col bound pos save

theorem beginArgs (ok : CodeOK r.encoded.body) (input : Input r (spaces xs)) (tokens : Tokens xs)
    (src : SourceAt w shadow r s loc lines last) (h : Active w env shadow loc lines pc s m)
    (cur : Cursor last (b::packed xs) s) (scratch : Count m.data 0)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar (s.put .X30 dst.toUInt64.toBitVec)))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Focus w env shadow r loc lines last 0 (spaces xs) dst t u ∧
      Console.cycle .terminal (gas+skipCost xs) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have a : At 0 pc s m := ⟨h.here.rep,Temps.Area.live h scratch⟩
  obtain ⟨t,u,fr,last',c,kept,eq⟩ := a.next tokens cur bl gas plain
  exact ⟨t,u,⟨ok,input,src.keep fr,(Kept.upper (n:=0) kept).active fr h last',c,last'.area.count,
    by simpa using input.length⟩,eq⟩

/-- Consume an extended statement name and its following spaces. The
first expression starts with no temporaries and the remaining budget. -/
theorem beginMarker {b : UInt8} (cmd : Statement.Command w env)
    (first : Statement.normalized cmd.row = Screen.mark b :: xs)
    (aligned : Screen.Aligned xs) (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following pc s m)
    (cur : Cursor last (body cmd.row) s) (scratch : Count m.data 0)
    (enough : Statement.reserve ≤ gas)
    (bl : Block.atInstruction pc s = .ok (.internal, located textpc%L.nextChar (s.put .X30 dst.toUInt64.toBitVec)))
    (code : (Record.expandByte (Char.ofNat b.toNat)).foldl Entry.Flow.Lexical.stepMode .code = .code := by rfl)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ j t u, Focus w env shadow cmd.row cmd.loc cmd.following last 0 (spaces xs) dst t u ∧
      Statement.reserve - 6382 ≤ j ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal j (.running none u) := by
  have full := Control.Tail.start cmd.ok
  rw [first] at full
  have tail := full.afterMarker code
  have input : Input cmd.row (spaces xs) := ⟨tail.spaced, aligned.spaces, Entry.Flow.space_free _⟩
  rw [Statement.physical cmd.ok, first] at cur
  have cost := skipBound tail
  have fits : 6382 ≤ gas := Nat.le_trans (by decide) enough
  obtain ⟨j, rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨t, u, h, eq⟩ := beginArgs cmd.ok input tail.toTokens src a
    (b := (Char.ofNat b.toNat).toNat.toUInt8) cur scratch bl j plain
  exact ⟨j, t, u, h, by omega, eq⟩

theorem advance (h : Focus w env shadow r loc lines last n (.char c::xs) pc s m)
    (input : Input r (spaces xs)) (used : Consumed (.char c::xs) (spaces xs))
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar (s.put .X30 dst.toUInt64.toBitVec)))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Frame s t nextRegs ∧ Focus w env shadow r loc lines last n (spaces xs) dst t u ∧
      Console.cycle .terminal (gas+skipCost xs) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨t, u, fr, _, next, eq⟩ := h.next input used bl gas plain
  exact ⟨t, u, fr, next, eq⟩

end Focus

end GWBasic.Proofs.Text.Evaluation
