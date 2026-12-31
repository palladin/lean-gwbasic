import GWBasic.Proofs.Text.Expression.Symbols.Heap.Bounds
import GWBasic.Proofs.Text.Expression.Symbols.Heap.Payload
import GWBasic.Proofs.Text.Expression.Symbols.Return
import GWBasic.Proofs.Text.Expression.Symbols.Resolve
import GWBasic.Proofs.Text.Control.Messages

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas compared compared_eq get_compared)
open Interactive.Entry.Flow (size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment)
open Spec (Code Datum Symbol)
open Spec.Session (perform)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst target : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {e : MachineData}
  {gas n a i j p last : Nat} {P : Invariant} {r : Fragment} {xs : Code} {b : UInt8} {st : Stack}
  {v : Datum} {pending : Spec.Pending} {k : Success} {sym : Symbol} {ix : List Nat} {ret : Int64}

namespace Heap

open Spec (Binding)

variable {row : Binding} {older : List Binding} {ptr off : Nat} {ctx : Context st dst ret}
  {ans : Option Nat}

/-! Scale the checked column-major index by the numeric width or by the full 256-byte string cell. -/

abbrev writes : List XReg := [.X16,.X19]

theorem string_width : tag sym.kind = 1 ↔ sym.kind = none := by
  cases sym.kind with
  | none => decide
  | some k => cases k <;> decide

theorem mul (value : s.get .X16 = .ofNat 64 i) (addr : s.get .X19 = .ofNat 64 p)
    (ty : s.get .X15 = tag sym.kind) :
    ∃ t, Frame s t [.X19] ∧ t.get .X19 = .ofNat 64 (p+i*sym.size) ∧
      Path 4 textpc%L.compareLetter_84 s resolved t := by
  have cmp : (compared s .X15 1).equal = true ↔ sym.kind = none := by
    rw [compared_eq,ty,beq_iff_eq,string_width]
  have p := steps% L.compareLetter_84 .. L.compareLetter_88 from s
  cases kind : sym.kind with
  | none =>
    rw [ite_eq_left (cmp.mpr kind)] at p
    have q := extendStep (extendStep p (textstep%L.indexString _)) (textstep%L.indexString_4 _)
    refine ⟨_,Frame.refl.cmp.put (by decide),?_,q⟩
    simp only [get_put,ite_true,get_compared,value,addr,Symbol.size,kind,BitVec.ofNat_add]
    rw [←BitVec.toNat_inj,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    omega
  | some k =>
    rw [ite_eq_right (fun e => by have test := cmp.mp e;rw [kind] at test;contradiction)] at p
    have q := extendStep (extendStep p (textstep%L.compareLetter_92 _)) (textstep%L.compareLetter_96 _)
    have width : tag sym.kind = .ofNat 64 sym.size := by
      rw [kind,Symbol.size,kind];cases k <;> rfl
    refine ⟨_,Frame.refl.cmp.put (by decide),?_,q⟩
    rw [get_put,ite_eq_left rfl,get_compared,get_compared,get_compared,value,addr,ty,width,
      BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_comm]

theorem stride (axes : Axes ix row.dimensions s) (base : s.get .X19 = .ofNat 64 (start row older+56))
    (ty : s.get .X15 = tag row.name.kind) :
    ∃ t, Frame s t writes ∧ t.get .X19 = .ofNat 64 (position row older (linear ix row.dimensions)) ∧
      Path 5 positionPC s resolved t := by
  let z := s.put .X16 (s.get .X17 * s.get .X20 + s.get .X16)
  have f : Frame s z [.X16] := Frame.refl.put (by decide)
  have val : z.get .X16 = .ofNat 64 (linear ix row.dimensions) := by
    unfold z
    rw [get_put,ite_eq_left rfl,axes.second,axes.width,axes.first,linear,
      BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_comm]
  obtain ⟨t,ft,pos,path⟩ := mul val ((f.reg _ (by decide)).trans base) ((f.reg _ (by decide)).trans ty)
  exact ⟨t,(f.weaken (by decide)).trans (ft.weaken (by decide)),pos,
    (Path.step (textstep%L.compareLetter_80 _)).add path⟩

/-! Select the matching scalar or array cell, with every rank and bound error accounted for. -/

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

/-! Finish resolution of an existing name, including the precise error on an invalid subscript. -/

open Spec.Action (resolve)

variable {done : Action.Done (Binding × Nat)}

theorem finish (h : Top w env shadow r loc lines last target (ctx.stack ptr false sym ix)
    n xs resolved s m) (name : row.name = sym) (rec : Record s row older)
    (part : List.IsSuffix (row::older) env.bindings)
    (found : env.lookup sym (!ix.isEmpty) = some row) (idx : row.offset ix = pure j)
    (lt : j < row.cells.size) (pos : s.get .X19 = .ofNat 64 (position row older j))
    (ty : s.get .X15 = tag sym.kind) (low : budget st xs+1304 ≤ gas)
    (cont : Resolved P w shadow r loc lines last dst ret st n xs sym ix pending done) :
    Matches (Related P) (done env (env.state w pending) (row,j))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 4
  obtain ⟨t,u,ft,top,_,eq⟩ := release h g
  obtain ⟨kind,cell⟩ := (rec.same ft.mem).cell lt
  rw [name] at kind cell
  rw [eq]
  exact cont row j top ((ft.reg _ (by decide)).trans pos)
    (by rw [kind];exact (ft.reg _ (by decide)).trans ty) cell
    ⟨name,found,idx,lt,older,part,rfl⟩ (by omega)

theorem existing (h : Top w env shadow r loc lines last target (ctx.stack ptr false sym ix)
    n xs hit s m) (q : Query ptr false sym ix s) (rec : Record s row older)
    (part : List.IsSuffix (row::older) env.bindings) (key : keyOf sym ix row) (lim : Indices ix)
    (found : env.lookup sym (!ix.isEmpty) = some row)
    (addr : s.get .X27 = .ofNat 64 (start row older)) (base : s.get .X19 = .ofNat 64 (start row older))
    (low : budget st xs+1322 ≤ gas)
    (cont : Resolved P w shadow r loc lines last dst ret st n xs sym ix pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (resolve w sym ix) done)
      (Console.cycle .terminal gas (.running none m)) := by
  have name : row.name = sym := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp key).1
  obtain ⟨g,rfl⟩ := splitGas gas 18
  obtain ⟨l,t,u,pc,le,ft,top,out,eq⟩ := access h q rec name lim addr base g
  rw [eq,resolve,Action.bind,Action.environment]
  simp only [found,Action.bind,specOffset rec.fields.2.2.2.1 lim]
  generalize off : offset ix row.dimensions = ans at out ⊢
  cases out with
  | error =>
    exact Control.Messages.badSubscript.message top.active pending (by
      change 148+3*22 ≤ l;unfold budget at low;omega)
  | ok lt pos =>
    exact finish top name (rec.same ft.mem) part found
      (by rw [specOffset rec.fields.2.2.2.1 lim,off];rfl) lt pos ((ft.reg _ (by decide)).trans q.kind) (by omega) cont

end Heap
end GWBasic.Proofs.Text.Expression.Symbols
