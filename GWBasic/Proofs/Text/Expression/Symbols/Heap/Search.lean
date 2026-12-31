import GWBasic.Proofs.Text.Expression.Symbols.Heap.Query

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment)
open Spec (Code Datum Symbol)
open Temps (At)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst next target : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData}
  {gas need n a i j p last : Nat} {r : Fragment} {xs : Code} {c : Char} {ds : List Char} {b : UInt8}
  {letter : Fin 26} {st : Stack} {v : Datum} {k : Success} {rs : List XReg} {sym : Symbol}
  {ix : List Nat} {bs : List UInt8} {ret : Int64} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (occupied entries chars view)

variable {row : Binding} {older rows : List Binding} {ptr : Nat}

/-! A length match bounds both buffers and pays for the entire letter loop. -/

theorem spelling (h : At n lettersPC s m) (q : Query ptr dim sym ix s) (rec : Record s row older)
    (addr : s.get .X27 = .ofNat 64 (start row older))
    (left : bytesAt s ptr (chars sym.name)) (fit : ptr + sym.name.length ≤ 63600)
    (len : row.name.name.length = sym.name.length) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n (if chars sym.name = chars row.name.name then hit else miss) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+282) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let k := gas + 280 - 7 * (chars sym.name).length
  have lower := rec.fields.1
  have upper := rec.fields.2.1
  have cap := (region rec.fits).2
  have le : gas ≤ k := by unfold k;rw [lengths];omega
  have pay : gas+282 = k+7*(chars sym.name).length+2 := by unfold k;rw [lengths];omega
  let step := k+7*(chars sym.name).length
  obtain ⟨z,hz,kz,ez⟩ := h.step (textstep%L.matchName_12 _) (step+1)
  obtain ⟨b,hb,kb,eb⟩ := hz.step (textstep%L.matchName_16 _) step
  let v := (s.put .X14 (s.get .X27 + 10)).put .X16 0
  have fr : Frame s v changes := by keep_registers
  have cur : At n textpc%L.compareLetter v b := hb
  obtain ⟨g,t,u,low,ft,last',kt,et⟩ := matchBytes (i:=0) (bs:=chars sym.name) (ds:=chars row.name.name)
    (ptr:=ptr) (p:=start row older + 10) cur ((fr.reg _ (by decide)).trans q.name)
    (by simp [v,get_put,addr,BitVec.ofNat_add]) (by simp [v,get_put])
    (by rw [fr.reg _ (by decide),q.length,lengths,Nat.zero_add])
    (by rw [lengths];omega) (by rw [lengths];omega) (by rw [lengths];omega)
    (left.same fr.mem) (rec.name.same fr.mem) (by rw [lengths,lengths,len]) (by rw [lengths];omega) k
  rw [pay]
  exact ⟨g,t,u,Nat.le_trans le low,fr.trans ft,last',kz.trans (kb.trans kt),ez.trans (eb.trans et)⟩

/-! One candidate record either matches the full key or transfers to the next link. -/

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

/-! Follow the little-endian link to the next older binding, stopping at null. -/

verify_text L.followingName_4 .. L.followingName_4

theorem follow (h : At n miss s m) (rec : Record s row older)
    (pos : s.get .X27 = .ofNat 64 (start row older)) (gas : Nat) :
    ∃ t u, Frame s t [.X19] ∧ At n textpc%L.matchSymbol t u ∧ CPU.PreservesUpper m.data u.data ∧
      t.get .X19 = .ofNat 64 (Variables.address older) ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have limit := (region rec.fits).2
  obtain ⟨z,hz,kz,ez⟩ := load16 h pos .X19 0 (by omega) (smaller older) rec.link (gas+1)
  obtain ⟨u,hu,ku,eu⟩ := hz.step (textstep%L.followingName_4 _) gas
  exact ⟨_,u,Frame.refl.put (by decide),hu,kz.trans ku,by simp [get_put],ez.trans eu⟩

theorem nonzero (rec : Record s row older) :
    (BitVec.ofNat 64 (Variables.address (row::older)) == 0) = false := by
  obtain ⟨lo,hi⟩ := region rec.fits
  change (BitVec.ofNat 64 (start row older) == 0) = false
  rw [beq_eq_false_iff_ne,ne_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat]
  change _ ≠ 0
  omega

abbrev scanRegs : List XReg := [.X0,.X14,.X16,.X19,.X20,.X21,.X27]

theorem inspect (h : Top w env shadow r loc lines last target st n xs textpc%L.matchSymbol s m)
    (q : Query ptr dim sym ix s) (rec : Record s row older) (id : Label r last ptr sym)
    (bounds : Indices ix) (addr : s.get .X19 = .ofNat 64 (start row older)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t scanRegs ∧
      Top w env shadow r loc lines last target st n xs (if keyOf sym ix row then hit else miss) t u ∧
      t.get .X27 = .ofNat 64 (start row older) ∧ t.get .X19 = .ofNat 64 (start row older) ∧
      Console.cycle .terminal (gas+294) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨l,hl,kl,el⟩ := h.machine.step (textstep%L.matchSymbol _) (gas+293)
  rw [addr,show (BitVec.ofNat 64 (start row older) == 0) = false from nonzero rec,ite_eq_right (by decide)] at hl
  obtain ⟨z,hz,kz,ez⟩ := point hl addr (smaller _) (gas+292)
  have f : Frame s (s.put .X27 (.ofNat 64 (start row older))) [.X27] := Frame.refl.put (by decide)
  obtain ⟨buf,_,le,lt⟩ := id.read h.source h.active.toLive
  obtain ⟨g,t,u,low,fr,hu,ku,eu⟩ := candidate hz (q.keep f) (rec.same f.mem) id bounds
    (by simp [get_put]) (buf.same f.mem) (by omega) gas
  have ft : Frame s t scanRegs := (f.weaken (by decide)).trans (fr.weaken (by decide))
  exact ⟨g,t,u,low,ft,h.move ft hu (kl.trans (kz.trans ku)),
    by rw [fr.reg _ (by decide),get_put,ite_eq_left rfl],
    (fr.reg _ (by decide)).trans ((f.reg _ (by decide)).trans addr),el.trans (ez.trans eu)⟩

/-! Follow links until the first matching binding or the null pointer. Seven instructions per occupied byte suffice. -/

variable {ctx : Context st dst ret}

def site (ans : Option Binding) : Int64 := if ans.isSome then hit else textpc%L.makeSymbol

inductive Found (sym : Symbol) (ix : List Nat) (rows : List Binding)
    (s : CPU.State) : Option Binding → Prop
  | none (null : s.get .X19 = 0) : Found sym ix rows s none
  | some {row : Binding} {older : List Binding} (rec : Record s row older) (part : List.IsSuffix (row::older) rows)
      (key : keyOf sym ix row) (pointer : s.get .X27 = .ofNat 64 (start row older))
      (addr : s.get .X19 = .ofNat 64 (start row older)) : Found sym ix rows s (some row)

theorem search (h : Top w env shadow r loc lines last target st n xs textpc%L.matchSymbol s m)
    (q : Query ptr dim sym ix s) (id : Label r last ptr sym) (bounds : Indices ix)
    (links : entries (view s) rows) (fits : occupied rows ≤ 60300) (part : List.IsSuffix rows env.bindings)
    (addr : s.get .X19 = .ofNat 64 (Variables.address rows)) (enough : need+7*occupied rows+1 ≤ gas) :
    let ans := rows.find? (keyOf sym ix)
    ∃ g t u, need ≤ g ∧ Top w env shadow r loc lines last target st n xs (site ans) t u ∧
      Query ptr dim sym ix t ∧ Found sym ix env.bindings t ans ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction rows generalizing s m gas with
  | nil =>
    obtain ⟨j,rfl⟩ := splitGas gas 1
    obtain ⟨u,hu,ku,eu⟩ := h.machine.step (textstep%L.matchSymbol _) j
    have zero : s.get .X19 = 0 := addr
    rw [zero,ite_eq_left (by decide)] at hu
    exact ⟨j,s,u,by omega,h.move (rs:=[]) .refl hu ku,q,.none zero,eu⟩
  | cons row older ih =>
    rw [entries] at links
    have record : Record s row older := ⟨fits,links.1⟩
    rw [used] at enough fits
    obtain ⟨j,rfl⟩ := splitGas gas 294
    obtain ⟨l,t,b,le,ft,top,pos,atRow,eq⟩ := inspect h q record id bounds addr j
    dsimp only
    rw [List.find?_cons,eq]
    by_cases key : keyOf sym ix row
    · rw [ite_eq_left key] at top
      rw [key]
      exact ⟨l,t,b,by omega,top,q.keep ft,.some (record.same ft.mem) part key pos atRow,rfl⟩
    rw [ite_eq_right key] at top
    rw [Bool.eq_false_iff.mpr key]
    obtain ⟨k,rfl⟩ := splitGas l 2
    obtain ⟨v,z,fv,hv,kv,addr',ev⟩ := follow top.machine (record.same ft.mem) pos k
    have live := top.move fv hv kv
    have sub : List.IsSuffix older (row::older) := ⟨[row],rfl⟩
    have same : view v = view s := by funext i;simp only [view,CPU.State.read,fv.mem,ft.mem]
    rw [ev]
    exact ih live ((q.keep ft).keep fv) (same.symm ▸ links.2) (by omega) (sub.trans part) addr' (by omega)

theorem lookup (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix)
    n xs textpc%L.selectName s m) (id : Label r last ptr sym) (bounds : Indices ix)
    (rank : s.get .X7 = .ofNat 64 ix.length) (enough : need+7*occupied env.bindings+5 ≤ gas) :
    let ans := env.lookup sym (!ix.isEmpty)
    ∃ g t u, need ≤ g ∧ Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix)
      n xs (site ans) t u ∧ Query ptr dim sym ix t ∧ Found sym ix env.bindings t ans ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨j,rfl⟩ := splitGas gas 4
  obtain ⟨t,u,top,q,first,eq⟩ := select h rank j
  have fit := top.active.saved.fits
  rw [eq]
  exact search top q id bounds top.active.saved.variables.bindings (by omega) ⟨[],rfl⟩ first (by omega)

end Heap
end GWBasic.Proofs.Text.Expression.Symbols
