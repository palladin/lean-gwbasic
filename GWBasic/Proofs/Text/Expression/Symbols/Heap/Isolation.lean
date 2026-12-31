import GWBasic.Proofs.Text.Expression.Symbols.Heap.Initialize

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Live SourceAt)
open Interactive.Entry.Flow (packed head size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Datum Symbol)
open Temps (At)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData}
  {gas n a i j p last : Nat} {r : Fragment} {xs : Code} {c : Char} {b : UInt8} {v : Datum}
  {k : Success} {sym : Symbol} {ix : List Nat} {bs : List UInt8} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (contains occupied entries entry chars view)

variable {row : Binding} {older rows : List Binding} {x : Word} {ptr : Nat} {dims : List Nat}

/-! Assemble the entire record inside its reserved interval without touching the source line. -/

def cost (sym : Symbol) (ix : List Nat) := 4*payloadSize sym ix + 1 + 5*sym.name.length + 2 + 6

theorem build (h : At n textpc%L.haveTop_24 s m)
    (q : Query ptr dim sym ix s) (amt : Amount sym ix s) (lim : Indices ix)
    (base : s.get .X27 = .ofNat 64 p) (pos : s.get .X19 = .ofNat 64 p)
    (old : s.get .X22 = .ofNat 64 (Variables.address rows))
    (small : 0 < sym.name.length ∧ sym.name.length ≤ 40)
    (lhs : ptr+sym.name.length ≤ 63600) (fit : p+(fresh sym ix).size ≤ 61324)
    (away : ptr+sym.name.length ≤ p ∨ p+(fresh sym ix).size ≤ ptr)
    (buf : bytesAt s ptr (chars sym.name)) (gas : Nat) :
    ∃ t u, Patch s t p (p+(fresh sym ix).size) ∧ Built t p sym ix rows ∧ At n resolved t u ∧
      CPU.PreservesUpper m.data u.data ∧ t.get .X19 = .ofNat 64 (p+56) ∧
      Console.cycle .terminal (gas+cost sym ix) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let c := gas+4*payloadSize sym ix+1
  let j := c+5*sym.name.length+2
  have lt := (amount sym lim).1
  have sum := total sym lim
  obtain ⟨a,l,wa,hl,kl,el⟩ := prefixStores h q lim small.2 base old (by omega) (j+2)
  have sizeA := prefixLen (sym:=sym) (ix:=ix) (rows:=rows)
  have sizeB := dimsLen (ix:=ix)
  have sizeC := lengths sym
  have sizeD := List.length_replicate (n:=payloadSize sym ix) (a:=(0:UInt8))
  have fa : Patch s a p (p+5) := Patch.written wa (by omega) (by omega) (by omega)
  have aa : Amount sym ix a := ⟨(wa.reg _ (by decide)).trans amt.bytes,
    (wa.reg _ (by decide)).trans amt.width,(wa.reg _ (by decide)).trans amt.height⟩
  obtain ⟨b,v,wb,hv,kv,ev⟩ := storeDimensions hl aa lim ((wa.reg _ (by decide)).trans base) (by omega) j
  have fb : Patch a b (p+6) (p+10) := Patch.written wb (by omega) (by omega) (by omega)
  have source := fb.keep (fa.keep buf (by omega) (by omega)) (by omega) (by omega)
  have reg : ∀ r : XReg, b.get r = s.get r :=
    fun r => (wb.reg _ (by simp)).trans (wa.reg _ (by simp))
  obtain ⟨d,k,wd,hk,kk,ek⟩ := writeName hv ((reg _).trans q.name) ((reg _).trans base)
    ((reg _).trans q.length) small lhs (by omega) (by omega) source c
  have fd : Patch b d (p+10) (p+56) := Patch.written wd (by omega) (by omega) (by omega)
  obtain ⟨t,u,wt,hu,ku,atCell,eu⟩ := zeroAll hk ((wd.reg _ (by decide)).trans ((reg _).trans base))
    ((wd.reg _ (by decide)).trans ((reg _).trans pos)) ((wd.reg _ (by decide)).trans ((reg _).trans amt.bytes))
    lim fit gas
  have ft : Patch d t (p+56) (p+(fresh sym ix).size) := Patch.written wt (by omega) (by omega) (by omega)
  have all : Patch s t p (p+(fresh sym ix).size) :=
    (fa.expand (by omega) (by omega)).trans ((fb.expand (by omega) (by omega)).trans
      ((fd.expand (by omega) (by omega)).trans (ft.expand (by omega) (by omega))))
  refine ⟨t,u,all,⟨?_,?_,?_,wt.bytes (by omega)⟩,hu,kl.trans (kv.trans (kk.trans ku)),atCell,?_⟩
  · exact ft.keep (fd.keep (fb.keep (wa.bytes (by omega)) (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega)
  · exact ft.keep (fd.keep (wb.bytes (by omega)) (by omega) (by omega)) (by omega) (by omega)
  · exact ft.keep (wd.bytes (by omega)) (by omega) (by omega)
  rw [show gas+cost sym ix = j+2+4 by unfold cost j c;omega]
  exact el.trans (ev.trans (ek.trans eu))

/-! Interpret the zero-filled bytes as an array of defaults for all four BASIC storage types. -/

theorem inView (buf : bytesAt s p bs) (lo : 1024 ≤ p) (hi : p+bs.length ≤ 61324) :
    contains (view s) p bs := by
  intro i lt
  rw [view,ite_eq_left (by omega)]
  exact buf _ lt

theorem defaultCell (sym : Symbol) (buf : contains (view s) p (List.replicate sym.size 0)) :
    Variables.cell (view s) p sym sym.zero := by
  cases sym with
  | mk name kind =>
    cases kind with
    | none =>
      refine ⟨rfl,by decide,by simp,?_⟩
      intro i lt
      change i < 1 at lt
      obtain rfl : i=0 := by omega
      have read := buf 0 (by rw [List.length_replicate];change 0<256;decide)
      rw [List.getElem_replicate] at read
      exact read
    | some k =>
      cases k <;> exact ⟨rfl,buf⟩

theorem fields (h : Built s (start (fresh sym ix) rows) sym ix rows)
    (id : Label r last ptr sym) (lim : Indices ix) (fit : occupied (fresh sym ix::rows) ≤ 60300) :
    entry (view s) (fresh sym ix) rows := by
  obtain ⟨lo,hi⟩ := region fit
  have enough : start (fresh sym ix) rows + 56 + payloadSize sym ix ≤ 61324 := by
    have eq : payloadSize sym ix = sym.size * (fresh sym ix).cells.size := by
      simp only [payloadSize,Binding.size, Nat.add_sub_cancel_left];rfl
    rw [eq];exact hi
  refine ⟨id.small.1,id.small.2,id.chars,?_,?_,?_,?_,?_,inView (p:=start (fresh sym ix) rows + 10) (bs:=chars sym.name) h.spelling (by omega) ?_,?_⟩
  · simpa [fresh] using lim.1
  · simp only [fresh,List.mem_map]
    rintro n ⟨x,mem,rfl⟩
    have := lim.2 _ mem
    omega
  · simp [fresh]
  · have eq := inView h.head lo (by rw [prefixLen];omega)
    simpa only [fresh,start,List.length_map,prefixBytes,codeOf] using! eq
  · have eq := inView h.dims (by omega) (by rw [dimsLen];omega)
    rcases shortList lim.1 with rfl|⟨a,rfl⟩|⟨a,b,rfl⟩ <;> exact eq
  · rw [lengths];have := id.small;omega
  · intro j lt
    have f : (fresh sym ix).cells[j] = sym.zero := by simp [fresh]
    rw [f]
    have count : (j+1)*sym.size ≤ payloadSize sym ix := by
      have mul := Nat.mul_le_mul_right sym.size lt
      rw [payloadSize,Binding.size,Nat.add_sub_cancel_left,Nat.mul_comm _ (fresh sym ix).cells.size]
      exact mul
    rw [Nat.succ_mul] at count
    have buf := inView h.zeros (by omega) (by rw [List.length_replicate];omega)
    apply defaultCell sym
    intro i le
    rw [List.length_replicate] at le
    have read := buf (j*sym.size+i) (by rw [List.length_replicate];omega)
    rw [List.getElem_replicate] at read ⊢
    rw [Nat.add_assoc]
    exact read

/-! Every older binding and cell lies above the new record, so inserting a name preserves them. -/

theorem preserve (h : Patch s t i j) (mem : contains (view s) p bs) (above : j ≤ p) :
    contains (view t) p bs := by
  intro k lt
  rw [←mem k lt,view,view]
  split
  · rename_i ok;exact h.read _ (by omega) (.inr (by omega))
  · rfl

theorem preserveCell (h : Patch s t i j) (mem : Variables.cell (view s) p sym v)
    (above : j ≤ p) : Variables.cell (view t) p sym v := by
  cases v with
  | num x => exact ⟨mem.1,preserve h mem.2 above⟩
  | str x => exact ⟨mem.1,mem.2.1,mem.2.2.1,preserve h mem.2.2.2 above⟩

theorem preserveEntry (h : Patch s t i j) (mem : entry (view s) row older)
    (above : j ≤ Variables.address (row::older)) : entry (view t) row older := by
  obtain ⟨lo,hi,ok,rank,extents,count,head,dims,name,cells⟩ := mem
  exact ⟨lo,hi,ok,rank,extents,count,preserve h head above,preserve h dims (by omega),
    preserve h name (by omega),fun k lt => preserveCell h (cells k lt) (by omega)⟩

theorem preserveEntries (h : Patch s t i j) (mem : entries (view s) rows)
    (above : j ≤ 61324 - occupied rows) : entries (view t) rows := by
  induction rows with
  | nil => trivial
  | cons row older ih =>
    rw [entries] at mem ⊢
    exact ⟨preserveEntry h mem.1 above,ih mem.2 (by rw [used] at above;omega)⟩

theorem installed (ok : space w env sym ix) (id : Label r last ptr sym) (lim : Indices ix)
    (h : Patch s t (start (fresh sym ix) env.bindings) (ceiling env))
    (built : Built t (start (fresh sym ix) env.bindings) sym ix env.bindings)
    (old : entries (view s) env.bindings) :
    entries (view t) (insert env sym ix).bindings := by
  have cap := fits ok
  have f : occupied (fresh sym ix::env.bindings) ≤ 60300 :=
    Nat.le_trans (Nat.le_add_left _ _) cap
  exact ⟨fields built id lim f,preserveEntries h old (Nat.le_refl _)⟩

/-! Both the direct command buffer and the stored program are disjoint from the free heap interval. -/

theorem apart (src : SourceAt w shadow r s loc lines last)
    (live : Live w env shadow pc s m p) :
    last+1 ≤ floor w ∨ 61440+(Statement.code r.origin).length = last := by
  cases src with
  | direct buf => exact .inr rfl
  | @stored pre post pos =>
    left
    have split : shadow.lines.flatMap record = (pre.map Row.encoded).flatMap record ++
          record r.origin.encoded ++ (post.map Row.encoded).flatMap record := by
        rw [pos.split,List.flatMap_append,List.map_cons,List.flatMap_cons,List.append_assoc]
    rw [floor,live.saved.table.used,←program_size,split,List.length_append,List.length_append,
      Entry.Store.Extended.record_length]
    change 1024 + ((pre.map Row.encoded).flatMap record).length + 2 + _ + 1 ≤ _
    omega

theorem away (src : SourceAt w shadow r s loc lines last)
    (live : Live w env shadow pc s m p) (id : Label r last ptr sym) :
    ptr+sym.name.length ≤ floor w ∨ 61440 ≤ ptr := by
  obtain ⟨_,_,le,_⟩ := id.read src live
  rcases apart src live with stored|direct
  · exact .inl (by omega)
  obtain ⟨pre,post,body,addr⟩ := id.address
  rw [body,List.length_append,List.length_append] at direct
  exact .inr (by omega)

theorem Patch.source (h : Patch s t i j) (hi : j ≤ 61324)
    (src : SourceAt w shadow r s loc lines last) : SourceAt w shadow r t loc lines last := by
  cases src with
  | direct buf =>
    have := Statement.code_bound r.origin
    exact .direct (h.keep buf (by rw [List.length_append,List.length_singleton];omega) (.inr (by omega)))
  | stored pos base mode num =>
    exact .stored pos ((h.reg _ (by decide)).trans base) ((h.reg _ (by decide)).trans mode)
      ((h.reg _ (by decide)).trans num)

theorem Patch.cursor (h : Patch s t i j) (lo : floor w ≤ i) (hi : j ≤ 61324)
    (src : SourceAt w shadow r s loc lines last) (live : Live w env shadow pc s m p)
    (input : Input r xs) (cur : Cursor last (packed xs) s) :
    Cursor last (packed xs) t := by
  have limit := cur.fits
  have len := cur.size
  refine ⟨limit,len,h.keep cur.data ?_ ?_,(h.reg _ (by decide)).trans cur.ptr,
    (h.reg _ (by decide)).trans cur.head⟩
  · rw [List.length_append,List.length_singleton];omega
  rw [List.length_append,List.length_singleton]
  rcases apart src live with stored|direct
  · exact .inl (by omega)
  obtain ⟨pre,eq⟩ := input.suffix.trans r.suffix
  rw [Statement.code,←eq,List.flatMap_append,List.length_append] at direct
  unfold packed
  exact .inr (by omega)

theorem Patch.stored (h : Patch s t i j) (lo : floor w ≤ i) (live : Live w env shadow pc s m p) :
    Stored shadow t := by
  have mem := live.stored
  have high : 1024 ≤ i := by unfold floor at lo;omega
  refine ⟨mem.capacity,(h.reg _ (by decide)).trans mem.current,.inr ?_,?_,
    h.keep mem.idle (by decide) (.inl (by simp;omega)),mem.typed,?_⟩
  · rw [h.reg _ (by decide),←program_size];exact live.limit
  · rw [floor,live.saved.table.used] at lo
    have := mem.capacity
    exact h.keep mem.listing (by rw [program_size];omega) (.inl (by rw [program_size];omega))
  intro l k
  have bound : (valueBytes (Interactive.scalar shadow l k)).length ≤ 8 := by
    cases Interactive.scalar shadow l k <;> simp [valueBytes,littleEndian]
  apply h.keep (mem.values l k) <;> cases k <;> simp only [slot] at * <;> omega

end Heap
end GWBasic.Proofs.Text.Expression.Symbols
