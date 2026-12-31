import GWBasic.Proofs.Text.Print.Using.Run
import GWBasic.Proofs.Text.Print.Using.View
import GWBasic.Proofs.Text.Expression.Calls.Write
import GWBasic.Proofs.Text.Terminal.Optional

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put compared splitGas)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)
open Expression.Calls (Space Slot)
open Entry.Flow (size)
open Statement (Fragment)
open Expression (Stack)
open Spec (Code)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat}
  {pc dst : Int64} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char} {v : Spec.Value}
  {d e : MachineData} {p : Word} {a : CPU.State} {str : String} {w shadow : Spec.Workspace}
  {env : Runtime} {loc : Option Nat} {lines : List Spec.Line} {stop : Nat} {xs : Code}
  {r : Fragment} {mask : String}

/-! The period consumes one column even if no fractional digit follows it. A mask without a period goes straight to the end of the field. -/

theorem fraction (h : At n (Part.integral.exit cs) s m) (win : Window s m.data cs)
    (zero : s.get .X7 = 0) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t countRegs ∧ At n textpc%L.maskEnd t u ∧
      Window t u.data (cs.drop (decimals cs)) ∧ t.get .X5 = s.get .X5+.ofNat 64 (decimals cs) ∧
      t.get .X7 = .ofNat 64 (decimals cs - 1) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2043) (.running none m) = Console.cycle .terminal g (.running none u) := by
  by_cases dot : cs.head? == some '.'
  · rw [Part.exit,ite_eq_left dot] at h
    obtain ⟨ds,rfl⟩ : ∃ ds, cs = '.'::ds := by
      cases cs with
      | nil => contradiction
      | cons c cs => simp at dot;exact ⟨_,by rw [dot]⟩
    obtain ⟨b,hb,kb,eb⟩ := h.step (textstep%L.fractionalHashes _) (gas+2042)
    let a := s.put .X5 (s.get .X5+1)
    have fa : Frame s a countRegs := Frame.refl.put (by decide)
    have pos : a.get .X5 = s.get .X5 + 1 := by simp [a,get_put]
    have wa := win.advance h hb fa kb pos
    have := wa.short
    obtain ⟨j,eq⟩ := splitGas (gas+2042) (8*ds.length+2)
    obtain ⟨g,t,u,low,ft,last,buf,ptr,cnt,k,run⟩ := countHashes .fractional hb wa j
    rw [show decimals ('.'::ds) = 1+hashes ds from rfl,Nat.add_comm 1,List.drop_succ_cons]
    refine ⟨g,t,u,by omega,fa.trans ft,last,buf,?_,?_,kb.trans k,by rw [eb,eq,run]⟩
    · rw [ptr,pos,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm (.ofNat 64 (hashes ds))];rfl
    simp [cnt,Part.count,get_put,zero]
  rw [Part.exit,ite_eq_right dot] at h
  rw [decimals,ite_eq_right dot]
  exact ⟨gas+2043,s,m,by omega,.refl,h,win,by simp,zero,.refl _,rfl⟩

theorem digitsRun (h : At n textpc%L.fieldHashes s m) (win : Window s m.data ('#'::cs))
    (zero : s.get .X7 = 0) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t countRegs ∧ At n textpc%L.maskEnd t u ∧
      Window t u.data (afterField ('#'::cs)) ∧
      t.get .X5 = s.get .X5+.ofNat 64 (fieldWidth ('#'::cs)) ∧
      t.get .X7 = .ofNat 64 (decimals (afterWhole ('#'::cs)) - 1) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4086) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := h.step (textstep%L.fieldHashes _) (gas+4085)
  let a := s.put .X5 (s.get .X5+1)
  have fa : Frame s a countRegs := Frame.refl.put (by decide)
  have pos : a.get .X5 = s.get .X5 + 1 := by simp [a,get_put]
  have wa := win.advance h hb fa kb pos
  have := wa.short
  obtain ⟨j,eq⟩ := splitGas (gas+4085) (8*cs.length+2)
  obtain ⟨l,c,d,lo,fc,hc,buf,ptr,cnt,kd,ed⟩ := countHashes .integral hb wa j
  obtain ⟨i,rfl⟩ := splitGas l 2043
  obtain ⟨g,t,u,low,ft,last,result,endPtr,val,k,run⟩ := fraction hc buf
    (by simp [cnt,Part.count,get_put,zero]) i
  rw [afterField,fieldWidth,nextHash,hashCount,ite_eq_left rfl]
  refine ⟨g,t,u,by omega,fa.trans (fc.trans ft),last,result,?_,val,kb.trans (kd.trans k),by rw [eb,eq,ed,run]⟩
  rw [endPtr,ptr,pos,BitVec.ofNat_add,BitVec.ofNat_add,←BitVec.add_assoc,
    BitVec.add_assoc (s.get .X5) 1,BitVec.add_comm (.ofNat 64 (hashes cs))]
  rfl

/-! The mask is kept in its original string slot. Stack writes record pointers into it without copying either literal. -/

section
open Expression (address StringAt)

def fieldAddress (p : Word) (str : String) : Word :=
  address p + 1 + .ofNat 64 (literal str.toList).length

def tailAddress (p : Word) (str : String) : Word :=
  fieldAddress p str + .ofNat 64 (fieldWidth (atField str.toList))

structure Left (p : Word) (mask : String) (d : MachineData) : Prop where
  slot : StringAt d p mask
  ptr : Slot d sp (address p+1)
  len : Slot d (sp+8) (.ofNat 64 (literal mask.toList).length)

structure Both (p : Word) (mask : String) (d : MachineData) : Prop extends Left p mask d where
  last : Slot d (sp+16) (tailAddress p mask)
  size : Slot d (sp+24) (.ofNat 64 (afterField (atField mask.toList)).length)

theorem Left.keep (h : Left p mask d) (k : CPU.PreservesUpper d e) : Left p mask e :=
  ⟨h.slot.keep k,h.ptr.keep (by decide) k (by decide),h.len.keep (by decide) k (by decide)⟩

theorem Both.keep (h : Both p mask d) (k : CPU.PreservesUpper d e) : Both p mask e :=
  ⟨h.toLeft.keep k,h.last.keep (by decide) k (by decide),h.size.keep (by decide) k (by decide)⟩

theorem View.same (h : View w env shadow r loc lines stop n xs pc s m)
    (last : At n dst s u) (space : Space u.data sp) (k : Expression.Calls.Preserved 262144 m.data u.data) :
    View w env shadow r loc lines stop n xs dst s u :=
  ⟨h.ok,h.input,h.source,k.active h.active (rs:=[]) .refl last space,h.cursor,last.area.count,h.capacity⟩

theorem assembled (ok : fieldWidth (atField mask.toList) ≤ 24) (old : p.toNat < n)
    (saved : Both p mask d) (width : Slot d (sp+32) (.ofNat 64 (fieldWidth (atField mask.toList))))
    (places : Slot d (sp+40) (.ofNat 64 (decimals (afterWhole (atField mask.toList)) - 1))) :
    Resident (pattern p mask ok) n d := by
  refine ⟨saved.slot,old,by decide,by decide,by decide,?_⟩
  intro i v mem
  simp only [Pattern.slots,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals refine ⟨by decide,by decide,?_⟩
  · exact saved.ptr
  · simp only [pattern,formatOf,String.length_ofList];exact saved.len
  · simp only [Pattern.suffix,Pattern.base,pattern,BitVec.ofNat_add,←BitVec.add_assoc];exact saved.last
  · simp only [pattern,formatOf,String.length_ofList];exact saved.size
  · exact width
  · exact places

end

/-! The machine subtracts the starting address from the end of the field and tests the full width before saving it and the fractional count. -/

theorem compareWidth (h : View w env shadow r loc lines stop n xs textpc%L.maskEnd_8 s m)
    (wide : s.get .X5 = s.get .X8 + .ofNat 64 width) (small : width ≤ 256) (gas : Nat) :
    ∃ t u, Frame s t [.X8] ∧ View w env shadow r loc lines stop n xs
      (if width ≤ 24 then textpc%L.maskEnd_20 else textpc%L.illegal) t u ∧
      t.get .X8 = .ofNat 64 width ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.maskEnd_8 _) (gas+2)
  rw [BitVec.shiftLeft_zero] at hb
  let a := s.put .X8 (s.get .X5-s.get .X8)
  have size : a.get .X8 = .ofNat 64 width := by
    rw [show a.get .X8 = s.get .X5-s.get .X8 by simp [a,get_put],wide,BitVec.add_comm,BitVec.add_sub_cancel]
  let t := compared a .X8 24
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.maskEnd_12 a) (gas+1)
  obtain ⟨u,last,k,eq⟩ := hd.step (textstep%L.maskEnd_16 t) gas
  have cmp : (t.ge && !t.equal) = true ↔ 24 < width := Terminal.higher small (by decide) size
  simp only [cmp,←Nat.not_le,ite_not] at last
  have fr : Frame s t [.X8] := (Frame.refl.put (by decide)).cmp
  have upper := kb.trans (kd.trans k)
  exact ⟨t,u,fr,h.move fr last upper,size,upper,by rw [eb,ed,eq]⟩

theorem storeFormat (h : View w env shadow r loc lines stop n xs textpc%L.maskEnd_20 s m)
    (saved : Both p mask m.data) (old : p.toNat < n) (ok : fieldWidth (atField mask.toList) ≤ 24)
    (wide : s.get .X8 = .ofNat 64 (fieldWidth (atField mask.toList)))
    (frac : s.get .X7 = .ofNat 64 (decimals (afterWhole (atField mask.toList))-1)) (gas : Nat) :
    ∃ u, View w env shadow r loc lines stop n xs textpc%L.maskEnd_24 s u ∧
      Resident (pattern p mask ok) n u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨u,last,stack,k,wi,pl,keep,eq⟩ := Expression.Calls.store h.machine h.stack .X8 .X7 32
    (cap:=262144) (by decide) (by decide) gas
  rw [wide] at wi
  rw [frac] at pl
  refine ⟨u,h.same last stack k,assembled ok old ?_ wi pl,eq⟩
  exact ⟨⟨k.string saved.slot,keep _ _ (by decide) (by decide) saved.ptr,
    keep _ _ (by decide) (by decide) saved.len⟩,
    keep _ _ (by decide) (by decide) saved.last,keep _ _ (by decide) (by decide) saved.size⟩

/-! At the end of the scan, subtract the cursor from the end of the mask and save the suffix pointer and length as a pair. -/

theorem storeAfter (h : View w env shadow r loc lines stop n xs textpc%L.maskEnd s m)
    (saved : Left p mask m.data)
    (win : Window s m.data (afterField (atField mask.toList))) (pos : s.get .X5 = tailAddress p mask)
    (gas : Nat) :
    ∃ t u, Frame s t [.X3] ∧ View w env shadow r loc lines stop n xs textpc%L.maskEnd_8 t u ∧
      Both p mask u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.maskEnd _) (gas+1)
  rw [BitVec.shiftLeft_zero] at hb
  let t := s.put .X3 (s.get .X3-s.get .X5)
  have f : Frame s t [.X3] := Frame.refl.put (by decide)
  have ready := h.move f hb kb
  obtain ⟨u,last,stack,k,ptr,len,keep,eq⟩ := Expression.Calls.store ready.machine ready.stack .X5 .X3 16
    (cap:=262144) (by decide) (by decide) gas
  rw [f.reg _ (by decide),pos] at ptr
  rw [show t.get .X3 = s.get .X3-s.get .X5 by simp [t,get_put],win.limit,BitVec.add_comm,BitVec.add_sub_cancel] at len
  have before := saved.keep kb
  exact ⟨t,u,f,ready.same last stack k,⟨⟨k.string before.slot,keep _ _ (by decide) (by decide) before.ptr,
    keep _ _ (by decide) (by decide) before.len⟩,ptr,len⟩,eb.trans eq⟩

theorem measure (h : View w env shadow r loc lines stop n xs textpc%L.fieldHashes s m)
    (saved : Left p mask m.data) (hit : atField mask.toList = '#'::cs)
    (ptr : s.get .X5 = fieldAddress p mask) (init : s.get .X8 = s.get .X5) (zero : s.get .X7 = 0)
    (limit : s.get .X3 = s.get .X5+.ofNat 64 (atField mask.toList).length) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ View w env shadow r loc lines stop n xs
      (if fieldWidth (atField mask.toList) ≤ 24 then textpc%L.maskEnd_20 else textpc%L.illegal) t u ∧
      Both p mask u.data ∧ t.get .X8 = .ofNat 64 (fieldWidth (atField mask.toList)) ∧
      t.get .X7 = .ofNat 64 (decimals (afterWhole (atField mask.toList)) - 1) ∧
      Console.cycle .terminal (gas+4091) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have short : (atField mask.toList).length < 256 := by
    rw [atField,List.length_drop,String.length_toList]
    have := saved.slot.short;omega
  have win : Window s m.data ('#'::cs) := by
    rw [←hit]
    refine ⟨?_,?_,short⟩
    · rw [ptr];exact dropBuffer (buffer saved.slot) _
    exact limit
  obtain ⟨l,a,b,lo,fa,ha,buf,pos,val,kb,eb⟩ := digitsRun h.machine win zero (gas+5)
  rw [←hit] at buf pos val
  have addr : a.get .X5 = tailAddress p mask := by rw [pos,ptr];rfl
  obtain ⟨i,rfl⟩ := splitGas l 5
  obtain ⟨c,d,fc,hc,both,ed⟩ := storeAfter (h.move fa ha kb) (saved.keep kb) buf addr (i+3)
  have dist : c.get .X5 = c.get .X8 + .ofNat 64 (fieldWidth (atField mask.toList)) := by
    rw [fc.reg _ (by decide),fc.reg _ (by decide),fa.reg .X8 (by decide),init,pos]
  obtain ⟨t,u,ft,last,size,ku,eu⟩ := compareWidth hc dist (by have := fieldBound (atField mask.toList);omega) i
  exact ⟨i,t,u,by omega,last,both.keep ku,size,(ft.reg _ (by decide)).trans ((fc.reg _ (by decide)).trans val),
    by rw [eb,ed,eu]⟩

/-! Record the length of the initial literal, remember the first hash in X8 and initialize the fractional counter. -/

open Expression (address StringAt)

theorem storeBefore (h : View w env shadow r loc lines stop n xs textpc%L.fieldStartMask s m)
    (slot : StringAt m.data p mask) (saved : Slot m.data sp (address p+1))
    (base : s.get .X17 = address p+1) (pos : s.get .X5 = fieldAddress p mask) (gas : Nat) :
    ∃ t u, Frame s t [.X0,.X8,.X7] ∧ View w env shadow r loc lines stop n xs textpc%L.fieldHashes t u ∧
      Left p mask u.data ∧ t.get .X8 = t.get .X5 ∧ t.get .X7 = 0 ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.fieldStartMask _) (gas+3)
  rw [BitVec.shiftLeft_zero] at hb
  let a := s.put .X0 (s.get .X5-s.get .X17)
  have f : Frame s a [.X0,.X8,.X7] := Frame.refl.put (by decide)
  have ready := h.move f hb kb
  obtain ⟨d,hd,stack,k,len,keep,ed⟩ := Expression.Calls.saveWord ready.machine ready.stack (.reg .X0) 8
    (cap:=262144) (by decide) (by decide) (gas+2)
  have size : a.get .X0 = .ofNat 64 (literal mask.toList).length := by
    rw [show a.get .X0 = s.get .X5-s.get .X17 by simp [a,get_put],pos,base,fieldAddress,
      BitVec.add_comm (address p+1),BitVec.add_sub_cancel]
  rw [Expression.Calls.value,size] at len
  have left : Left p mask d.data :=
    ⟨k.string (slot.keep kb),keep _ _ (by decide) (by decide) (saved.keep (by decide) kb (by decide)),len⟩
  obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.fieldStartMask_8 _) (gas+1)
  obtain ⟨u,last,ku,eu⟩ := he.step (textstep%L.fieldStartMask_12 _) gas
  have ft : Frame a ((a.put .X8 (a.get .X5)).put .X7 0) [.X0,.X8,.X7] :=
    (Frame.refl.put (by decide)).put (by decide)
  exact ⟨_,u,f.trans ft,(ready.same hd stack k).move ft last (ke.trans ku),left.keep (ke.trans ku),
    by simp [get_put],by simp [get_put],by rw [eb,ed,ee,eu]⟩

theorem parseRun (h : View w env shadow r loc lines stop n xs textpc%L.fieldStartMask s m)
    (slot : StringAt m.data p mask) (saved : Slot m.data sp (address p+1))
    (base : s.get .X17 = address p+1) (pos : s.get .X5 = fieldAddress p mask)
    (win : Window s m.data (atField mask.toList)) (hit : atField mask.toList = '#'::cs)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ View w env shadow r loc lines stop n xs
      (if fieldWidth (atField mask.toList) ≤ 24 then textpc%L.maskEnd_20 else textpc%L.illegal) t u ∧
      Both p mask u.data ∧ t.get .X8 = .ofNat 64 (fieldWidth (atField mask.toList)) ∧
      t.get .X7 = .ofNat 64 (decimals (afterWhole (atField mask.toList)) - 1) ∧
      Console.cycle .terminal (gas+4095) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,b,fr,ha,left,init,zero,eb⟩ := storeBefore h slot saved base pos (gas+4091)
  rw [eb]
  exact measure ha left hit ((fr.reg _ (by decide)).trans pos) init zero
    (by rw [fr.reg _ (by decide),fr.reg _ (by decide),win.limit]) gas

end GWBasic.Proofs.Text.Print.Using
