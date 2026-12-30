import GWBasic.Proofs.Text.Expression.Symbols.Heap.Stride
import GWBasic.Proofs.Text.Expression.Symbols.Return

/-! Select the matching scalar or array cell, with every rank and bound error accounted for. -/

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


inductive Access (row : Binding) (older : List Binding) (s : CPU.State) : Int64 → Option Nat → Prop
  | error : Access row older s invalid none
  | ok {j : Nat} (lt : j < row.cells.size) (addr : s.get .X19 = .ofNat 64 (position row older j)) :
    Access row older s resolved (some j)

abbrev touched : List XReg := [.X0,.X16,.X17,.X19,.X20,.X21]

theorem array (h : Top w env shadow r loc lines last target (ctx.stack ptr false sym ix)
    n xs textpc%L.compareLetter_64 s m)
    (rec : Record s row older) (lim : Indices ix) (same : ix.length = row.dimensions.length)
    (axes : Axes ix row.dimensions s) (base : s.get .X19 = .ofNat 64 (start row older+56))
    (ty : s.get .X15 = tag row.name.kind) (gas : Nat) :
    ∃ g t u pc, gas ≤ g ∧ Frame s t touched ∧
      Top w env shadow r loc lines last target (ctx.stack ptr false sym ix) n xs pc t u ∧
      Access row older t pc (offset ix row.dimensions) ∧
      Console.cycle .terminal (gas+9) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨z,fz,pz⟩ := bounds axes lim rec
  rw [offset,ite_eq_right (fun k => k same)]
  by_cases ok : valid ix row.dimensions
  case neg =>
    rw [ite_eq_right ok] at pz
    unfold valid at ok
    rw [ite_eq_right ok]
    obtain ⟨g,u,le,hu,ku,eu⟩ := h.machine.walk pz (gas+5)
    exact ⟨g,z,u,_,by omega,fz.weaken (by decide),h.move fz hu ku,.error,eu⟩
  rw [ite_eq_left ok] at pz
  unfold valid at ok
  rw [ite_eq_left ok]
  have nextAxes : Axes ix row.dimensions z :=
    ⟨(fz.reg _ (by decide)).trans axes.first,(fz.reg _ (by decide)).trans axes.second,
      (fz.reg _ (by decide)).trans axes.width,(fz.reg _ (by decide)).trans axes.height⟩
  obtain ⟨t,ft,pos,path⟩ := stride nextAxes ((fz.reg _ (by decide)).trans base) ((fz.reg _ (by decide)).trans ty)
  obtain ⟨g,u,le,hu,ku,eu⟩ := h.machine.walk (pz.add path) gas
  have fr := (fz.weaken (more:=writes) (by decide)).trans ft
  exact ⟨g,t,u,_,le,fr.weaken (by decide),h.move fr hu ku,.ok (within rec ok) pos,eu⟩

theorem access (h : Top w env shadow r loc lines last target (ctx.stack ptr false sym ix) n xs hit s m)
    (q : Query ptr false sym ix s) (rec : Record s row older) (name : row.name = sym)
    (lim : Indices ix) (addr : s.get .X27 = .ofNat 64 (start row older))
    (base : s.get .X19 = .ofNat 64 (start row older)) (gas : Nat) :
    ∃ g t u pc, gas ≤ g ∧ Frame s t touched ∧
      Top w env shadow r loc lines last target (ctx.stack ptr false sym ix) n xs pc t u ∧
      Access row older t pc (offset ix row.dimensions) ∧
      Console.cycle .terminal (gas+18) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨g,t,u,le,ft,top,pos,eq⟩ := rank h q rec lim addr base (gas+12)
  rw [eq]
  unfold rankSite at top
  by_cases same : ix.length = row.dimensions.length
  case neg =>
    rw [ite_eq_left same] at top
    rw [offset,ite_eq_left same]
    exact ⟨g,t,u,_,by omega,ft.weaken (by decide),top,.error,rfl⟩
  rw [ite_eq_right (fun k => k same)] at top
  by_cases scalar : ix.length = 0
  · rw [ite_eq_left scalar] at top
    have zero := List.eq_nil_of_length_eq_zero (same.symm.trans scalar)
    have off : offset ix row.dimensions = some 0 := by rw [zero,List.eq_nil_of_length_eq_zero scalar];rfl
    have lt : 0 < row.cells.size := by rw [rec.fields.2.2.2.2.2.1,zero];decide
    rw [off]
    exact ⟨g,t,u,_,by omega,ft.weaken (by decide),top,.ok lt (by simpa [position] using pos same),rfl⟩
  rw [ite_eq_right scalar] at top
  obtain ⟨j,rfl⟩ := splitGas g 12
  obtain ⟨v,z,fv,hv,axes,ev⟩ := dimensions top (rec.same ft.mem) ((ft.reg _ (by decide)).trans addr) (j+9)
  have f : Frame s v touched := (ft.weaken (by decide)).trans (fv.weaken (by decide))
  obtain ⟨g,a,b,pc,lj,fa,ha,hit,ea⟩ := array hv (rec.same f.mem) lim same axes
    ((fv.reg _ (by decide)).trans (pos same)) (by rw [name];exact (q.keep f).kind) j
  exact ⟨g,a,b,pc,by omega,f.trans fa,ha,hit,ev.trans ea⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
