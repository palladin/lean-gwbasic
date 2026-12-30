import GWBasic.Proofs.Text.Print.Using.Total

/-! The BASIC cursor stays live with the 64-byte format frame below the caller. The numeric renderer only touches memory beyond the end of the source. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}
open Expression.Calls (Space Slot)
open Spec.Text (Field)
variable {fmt : Field}

open ImageIndex (opcode codeSize)
variable {pat : Pattern} {off cols col : Nat} {str : String}

open Entry.Flow (head packed size)
open Entry.Store.Extended (CodeOK)
open Entry.Packed (Holds)
open Statement (Fragment Cursor)
open Expression (Stack args rest budget Input Success Top Consumed)
open Expression.Temps (Kept Count skipCost)
open Spec (Code Datum)
open Spec.Session (perform lift)
open Evaluation (Focus)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {stop : Nat} {xs ys raw tail : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}

open Control.Reference (keep)
open Control.Path (nextRegs)

structure View (w : Spec.Workspace) (env : Runtime) (shadow : Spec.Workspace)
    (r : Fragment) (loc : Option Nat) (lines : List Spec.Line) (last n : Nat)
    (xs : Code) (pc : Int64) (s : CPU.State) (m : MachineState) : Prop where
  ok : CodeOK r.encoded.body
  input : Input r xs
  source : Control.SourceAt w shadow r s loc lines last
  active : Control.Active w env shadow loc lines pc s m sp
  cursor : Cursor last (packed xs) s
  counter : Count m.data n
  capacity : n + (args xs).length ≤ 255

namespace View

theorem stack (h : View w env shadow r loc lines stop n xs pc s m) : Space m.data sp := by
  refine ⟨by rw [h.active.here.stack];rfl,by decide,by decide,by decide,?_⟩
  intro i lo hi
  exact h.active.saved.persistent.mapped i (by unfold StableRange;omega)

theorem machine (h : View w env shadow r loc lines last n xs pc s m) : At n pc s m :=
  ⟨h.active.here.rep,Expression.Temps.Area.live h.active h.counter⟩

theorem move (h : View w env shadow r loc lines last n xs pc s m)
    (fr : Frame s t rs) (after : At n dst t u) (kept : CPU.PreservesUpper m.data u.data)
    (save : ∀ r ∈ [XReg.X1,.X4,.X9,.X10,.X11,.X12,.X13,.X24],r ∉ rs := by decide) :
    View w env shadow r loc lines last n xs dst t u :=
  ⟨h.ok,h.input,h.source.keep fr (save _ (by decide)) (save _ (by decide)) (save _ (by decide)),
    (Kept.upper (n:=n) kept).active fr h.active after (save _ (by decide)) (save _ (by decide))
      (save _ (by decide)) (save _ (by decide)) (save _ (by decide)) (save _ (by decide)),
    keep h.cursor fr (save _ (by decide)) (save _ (by decide)),after.area.count,h.capacity⟩

theorem update
    (h : View w env shadow r loc lines last n xs pc s m)
    (fr : Frame s t rs) (after : At n dst t u) (kept : CPU.PreservesUpper m.data u.data)
    (col : Nat) (bound : col ≤ 80) (pos : t.get .X13 = .ofNat 64 col)
    (save : ∀ r ∈ [XReg.X1,.X4,.X9,.X10,.X11,.X12,.X24],r ∉ rs := by decide) :
    View w (env.move col bound) shadow r loc lines last n xs dst t u := by
  have live := h.active.move fr after.rep kept (save _ (by decide)) (save _ (by decide))
  exact ⟨h.ok,h.input,h.source.keep fr (save _ (by decide)) (save _ (by decide)) (save _ (by decide)),
    ⟨live,h.active.origin.keep (fr.reg _ (save _ (by decide))) (fr.reg _ (save _ (by decide)))
      (fr.reg _ (save _ (by decide))),pos,h.active.frames.same fr.mem⟩,
    keep h.cursor fr (save _ (by decide)) (save _ (by decide)),after.area.count,h.capacity⟩

theorem advance (h : View w env shadow r loc lines last n (.char c::xs) pc s m)
    (input : Input r (Spec.spaces xs)) (used : Consumed (.char c::xs) (Spec.spaces xs))
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar (s.put .X30 dst.toUInt64.toBitVec)))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, CPU.PreservesUpper m.data u.data ∧ View w env shadow r loc lines last n (Spec.spaces xs) dst t u ∧
      Console.cycle .terminal (gas+skipCost xs) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨t,u,fr,last',cur,kept,eq⟩ := h.machine.next h.input.toTail.toTokens.tail
    (b:=c.toNat.toUInt8) h.cursor bl gas plain
  exact ⟨t,u,kept,⟨h.ok,input,h.source.keep fr,(Kept.upper (n:=n) kept).active fr h.active last',
    cur,last'.area.count,by have := h.capacity;have := used.shorter;omega⟩,eq⟩

theorem limit (h : View w env shadow r loc lines stop n xs pc s m) : stop < 64000 := by
  cases h.source with
  | direct =>
    unfold Fragment.stop
    have := Statement.code_bound r.origin
    omega
  | stored pos =>
    have fits := (h.active.recordAt pos).fits
    rw [Entry.Store.Extended.record_length] at fits
    unfold Control.stop
    omega

theorem preserved (h : View w env shadow r loc lines stop n xs pc s m)
    (fr : Scratch 64000 s t fixed)
    (last : At n dst t u) (kept : CPU.PreservesUpper m.data u.data) :
    View w env shadow r loc lines stop n xs dst t u := by
  have low : Scratch 64000 s t Stack.statementRegs := fr.weaken (by decide) (by decide)
  refine ⟨h.ok,h.input,Stack.callerSource h.source low,
    Stack.callerActive h.active low last (Expression.Temps.Kept.upper (n:=n) kept),?_,
    last.area.count,h.capacity⟩
  have cur := h.cursor
  refine ⟨cur.fits,cur.size,low.low cur.data ?_,
    (fr.reg _ (by decide)).trans cur.ptr,(fr.reg _ (by decide)).trans cur.head⟩
  have := limit h
  have := cur.size
  rw [List.length_append,List.length_singleton]
  omega

end View

end GWBasic.Proofs.Text.Print.Using
