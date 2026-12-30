import GWBasic.Proofs.Text.Expression.Symbols.Heap.Rank

/-! Read the two extents and restore both indices, using stride one and index zero for a missing axis. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (contains occupied entries entry chars view)
open ImageIndex (opcode codeSize)
variable {row : Binding} {older rows : List Binding} {x y : Word} {ptr off : Nat}

variable {ctx : Context st dst ret}

variable {dims : List Nat} {ans : Option Nat}


structure Axes (ix dims : List Nat) (s : CPU.State) : Prop where
  first : s.get .X16 = .ofNat 64 (sub ix 0)
  second : s.get .X17 = .ofNat 64 (sub ix 1)
  width : s.get .X20 = .ofNat 64 (extent dims 0)
  height : s.get .X21 = .ofNat 64 (extent dims 1)

theorem dimensions (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix)
    n xs bodyPC s m) (rec : Record s row older)
    (addr : s.get .X27 = .ofNat 64 (start row older)) (gas : Nat) :
    ∃ t u, Frame s t [.X16,.X17,.X20,.X21] ∧
      Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix)
        n xs textpc%L.compareLetter_64 t u ∧ Axes ix row.dimensions t ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨lo,hi⟩ := region rec.fits
  have buf : bytesAt s (start row older+6)
      (littleEndian (extent row.dimensions 0) 2 ++ littleEndian (extent row.dimensions 1) 2) := by
    apply memory (p:=start row older + 6) rec.fields.2.2.2.2.2.2.2.1 (by omega)
    simp only [littleEndian,List.length_append,List.length_map,List.length_range]
    omega
  obtain ⟨w1,w2⟩ := bytesAt.append.mp buf
  change bytesAt s (start row older + 8) _ at w2
  obtain ⟨l,hl,kl,el⟩ := load16 h.machine addr .X20 6 (by omega)
    (by have := extent_bound rec 0;omega) w1 (gas+2)
  obtain ⟨v,hv,kv,ev⟩ := load16 hl (p:=start row older) (by simp [get_put,addr]) .X21 8 (by omega)
    (by have := extent_bound rec 1;omega) (w2.same rfl) (gas+1)
  have sp : Space m.data ctx.p := Space.live h
  have lo' := sp.lower
  have hi' := ctx.upper
  have off := ctx.offset
  have pair := kl.trans kv
  obtain ⟨first,z⟩ := Calls.retrieve h
  obtain ⟨second,_⟩ := Calls.retrieve z
  have first' : Slot m.data (ctx.p+64) (.ofNat 64 (sub ix 0)) := first
  have second' : Slot m.data (ctx.p+72) (.ofNat 64 (sub ix 1)) := second
  obtain ⟨u,last',ku,eu⟩ := Calls.two hv (sp.keep pair) .X16 .X17 64
    (first'.keep (by omega) pair) (second'.keep (by omega) pair) gas
  refine ⟨_,u,?_,h.move (rs:=[.X16,.X17,.X20,.X21]) (by keep_registers) last' (pair.trans ku),?_,
    el.trans (ev.trans eu)⟩
  · keep_registers
  constructor <;> simp [get_put]

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
