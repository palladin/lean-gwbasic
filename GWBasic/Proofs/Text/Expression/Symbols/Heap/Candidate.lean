import GWBasic.Proofs.Text.Expression.Symbols.Heap.Spelling

/-! One candidate record either matches the full key or transfers to the next link. -/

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


theorem candidate (h : At n textpc%L.matchSymbol_8 s m) (q : Query ptr dim sym ix s)
    (rec : Record s row older) (id : Label r last ptr sym) (bounds : Indices ix)
    (addr : s.get .X27 = .ofNat 64 (start row older))
    (left : bytesAt s ptr (chars sym.name)) (fit : ptr + sym.name.length ≤ 63600) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n (if keyOf sym ix row then hit else miss) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+292) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have limit := (region rec.fits).2
  have small := rec.fields.2.2.2.1
  obtain ⟨d,hd,kd,ed⟩ := load8 h addr .X0 2 (by omega) rec.kind (gas+291)
  let t := s.put .X0 (CPU.widen (codeOf row.name))
  have ft : Frame s t [.X0] := Frame.refl.put (by decide)
  obtain ⟨a,fa,pa⟩ := typeTest (s:=t) (row:=row) (by simp [t,get_put,widenCode])
    ((ft.reg _ (by decide)).trans q.kind)
  obtain ⟨j,u,lj,hu,ku,eu⟩ := hd.walk pa (gas+289)
  have f : Frame s a [.X0] := ft.trans (fa.weaken (by decide))
  rw [ed,eu]
  simp only [key_iff rec id]
  by_cases ty : tag row.name.kind = tag sym.kind
  case neg =>
    rw [ite_eq_right ty] at hu
    rw [ite_eq_right (fun k => ty k.1)]
    exact ⟨j,a,u,by omega,f.weaken (by decide),hu,kd.trans ku,rfl⟩
  rw [ite_eq_left ty] at hu
  obtain ⟨l,rfl⟩ := splitGas j 4
  obtain ⟨b,hb,kb,eb⟩ := load8 hu ((f.reg _ (by decide)).trans addr) .X0 3
    (by omega) (rec.same f.mem).rank (l+3)
  have fb : Frame s (a.put .X0 (CPU.widen row.dimensions.length.toUInt8)) [.X0] := f.put (by decide)
  have pb := arrayTest (i:=row.dimensions.length) (by rw [get_put,ite_eq_left rfl,fieldByte _ (by omega)])
    ((fb.reg _ (by decide)).trans q.rank) small bounds.1
  obtain ⟨j,v,lj',hv,kv,ev⟩ := hb.walk pb l
  have kept := kd.trans (ku.trans (kb.trans kv))
  rw [eb,ev]
  by_cases arr : row.dimensions.length = 0 ↔ ix.length = 0
  case neg =>
    rw [ite_eq_right arr] at hv
    rw [ite_eq_right (fun k => arr k.2.1)]
    exact ⟨j,_,v,by omega,fb.weaken (by decide),hv,kept,rfl⟩
  rw [ite_eq_left arr] at hv
  obtain ⟨i,rfl⟩ := splitGas j 3
  obtain ⟨c,hc,kc,ec⟩ := load8 hv ((fb.reg _ (by decide)).trans addr) .X0 4 (by omega)
    (rec.same fb.mem).length (i+2)
  have fc : Frame s ((a.put .X0 (CPU.widen row.dimensions.length.toUInt8)).put .X0
    (CPU.widen row.name.name.length.toUInt8)) [.X0] := fb.put (by decide)
  obtain ⟨z,fz,pz⟩ := sizeTest (i:=row.name.name.length) (by rw [get_put,ite_eq_left rfl,fieldByte _ rec.fields.2.1])
    ((fc.reg _ (by decide)).trans q.length) rec.fields.2.1 id.small.2
  obtain ⟨j,d,lj'',hd,kd,ed⟩ := hc.walk pz i
  have fr := fc.trans (fz.weaken (by decide))
  have kd' := kept.trans (kc.trans kd)
  rw [ec,ed]
  by_cases len : row.name.name.length = sym.name.length
  case neg =>
    rw [ite_eq_right len] at hd
    rw [ite_eq_right (fun k => len k.2.2.1)]
    exact ⟨j,z,d,by omega,fr.weaken (by decide),hd,kd',rfl⟩
  rw [ite_eq_left len] at hd
  obtain ⟨g,rfl⟩ := splitGas j 282
  obtain ⟨left',t,u,low,ft,last',kt,et⟩ := spelling hd (q.keep fr) (rec.same fr.mem)
    ((fr.reg _ (by decide)).trans addr) (left.same fr.mem) fit len g
  simp only [ty,arr,len,true_and]
  exact ⟨left',t,u,by omega,(fr.weaken (by decide)).trans ft,last',kd'.trans kt,et⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
