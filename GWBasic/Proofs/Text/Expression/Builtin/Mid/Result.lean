import GWBasic.Proofs.Text.Expression.Builtin.Mid.Guard
import GWBasic.Proofs.Text.Expression.Builtin.Mid.Protect

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment)
open Control (Correction)
open Spec (Code Datum)
open Interactive.Entry.Flow (size)
open Temps (At Kept)
open Spec.Session (perform)
open Control.Reference (keep)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs : Code} {P : Invariant} {last : Nat} {a n : Nat} {v : Datum}
  {pending : Spec.Pending} {k : Success} {st : Stack} {b : UInt8}

namespace Builtin

open Calls (Space Slot)

variable {zs : Code} {target : Int64} {x : String} {i : Word}

namespace Mid

open Temps (ptr plus)
open High (HasByte)
open Literal (Copied)

variable {j count first : Nat} {e : MachineData} {c : Context st dst .mid}

/-! One checked indexed load, two cursor increments and one indexed store. -/

verify_text L.substringByte_20 .. L.substringByte_24
verify_text L.substringByte_32 .. L.substringByte_32

abbrev regs : List XReg := [.X0,.X20,.X3]

theorem put (h : At (n+1) textpc%L.substringByte_28 t u) (span : Span n i x first count j s m.data)
    (lt : j < (chars x first count).length) (fr : Frame s t regs) (k : CPU.PreservesUpper m.data u.data)
    (byte : CPU.byte (t.get .X0) = (chars x first count)[j].toNat.toUInt8)
    (pos : t.get .X20 = .ofNat 64 (first+(j+1))) (inc : t.get .X3 = .ofNat 64 (j+1))
    (gas : Nat) :
    ∃ b, At (n+1) textpc%L.substringByte_32 t b ∧ Span n i x first count (j+1) t b.data ∧
      Kept n u.data b.data ∧
      Console.cycle .terminal (gas+1) (.running none u) = Console.cycle .terminal gas (.running none b) := by
  let addr := ptr n + BitVec.ofNat 64 (j+1)
  have := span.small
  have := span.amount
  have size := lt
  rw [length] at size
  have p : addr.toNat = Temps.start n + (j+1) := plus span.small (by omega)
  have hi : addr.toNat < 139264 := by rw [p,Temps.start];omega
  have mapped := h.area.mapped addr (by rw [p,Temps.start];omega) hi
  have loc : t.get .X16 + t.get .X3 = addr := by rw [(span.slot.keep fr).base,inc]
  have act := Temps.storeIndexed (pc := textpc%L.substringByte_28) (h.rep.state.data.pc t.pc)
    .X0 .X16 .X3 loc byte mapped
  obtain ⟨after,kept,eq⟩ := h.save (by omega : Temps.start n ≤ addr.toNat) hi act gas
  refine ⟨_,after,⟨span.older,kept.string span.older (span.src.keep k),span.small,span.slot.keep fr,
    span.pos,span.bound,span.amount,lt,?_,(fr.reg _ (by decide)).trans span.pointer,pos,
    (fr.reg _ (by decide)).trans span.requested,(fr.reg _ (by decide)).trans span.len,inc⟩,kept,eq⟩
  rw [List.take_succ_eq_append_getElem lt]
  have len : ((chars x first count).take j).length = j := by rw [List.length_take,Nat.min_eq_left (by omega)]
  have push := (span.copied.keep span.small (by omega) k).push span.small (by omega) (chars x first count)[j]
  rw [len] at push
  exact push

theorem copy (h : At (n+1) textpc%L.substringByte_16 s m)
    (span : Span n i x first count j s m.data) (lt : j < (chars x first count).length) (gas : Nat) :
    ∃ t u, Frame s t regs ∧ At (n+1) textpc%L.substringByte t u ∧
      Span n i x first count (j+1) t u.data ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have loc : s.get .X19 + s.get .X20 = address i + .ofNat 64 (first+j) := by rw [span.pointer,span.cursor]
  have act := Temps.loadIndexed (pc := textpc%L.substringByte_16) (h.rep.state.data.pc s.pc)
    .X0 .X19 .X20 loc (span.read lt)
  obtain ⟨a,ha,ka,xa⟩ := h.assign act (gas+4)
  let q := s.put .X0 (CPU.widen (chars x first count)[j].toNat.toUInt8)
  let w := q.put .X20 (q.get .X20 + 1)
  let t := w.put .X3 (w.get .X3 + 1)
  have fr : Frame s t regs := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  have pos : t.get .X20 = .ofNat 64 (first+(j+1)) := by
    simp [q,w,t,get_put,span.cursor,←Nat.add_assoc]
    simp only [BitVec.ofNat_add]
  have inc : t.get .X3 = .ofNat 64 (j+1) := by
    simp [q,w,t,get_put,span.index]
    simp only [BitVec.ofNat_add]
  have byte : CPU.byte (t.get .X0) = (chars x first count)[j].toNat.toUInt8 := by
    simp [q,w,t,get_put]
    exact (by decide +kernel : ∀ b : UInt8, CPU.byte (CPU.widen b) = b) _
  obtain ⟨b,hb,kb,xb⟩ := ha.step (textstep%L.substringByte_20 q) (gas+3)
  obtain ⟨d,hd,kd,xd⟩ := hb.step (textstep%L.substringByte_24 w) (gas+2)
  have high := (ka.trans kb).trans kd
  obtain ⟨e,he,updated,ke,xe⟩ := put hd span lt fr high byte pos inc (gas+1)
  obtain ⟨u,last',ku,eq⟩ := he.step (textstep%L.substringByte_32 t) gas
  exact ⟨t,u,fr,last',updated.keep Frame.refl ku,((Kept.upper high).trans ke).trans (.upper ku),
    xa.trans (xb.trans (xd.trans (xe.trans eq)))⟩

/-! A bounded MID$ copy reads exactly the selected characters. A starting index past the end returns the empty string. -/

verify_text L.substringEnd_4 .. L.substringEnd_4

theorem loop (h : At (n+1) textpc%L.substringByte s m)
    (span : Span n i x first count j s m.data) (rem : Nat)
    (left : j + rem = (chars x first count).length) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t regs ∧ At (n+1) textpc%L.substringEnd t u ∧
      Span n i x first count (chars x first count).length t u.data ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+9*rem+4) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction rem generalizing s m j gas with
  | zero =>
    simp only [Nat.add_zero] at left
    subst j
    obtain ⟨g,t,u,le,fr,last',value,k,eq⟩ := guard h span gas
    rw [dest,ite_eq_right (by omega)] at last'
    exact ⟨g,t,u,le,fr.weaken (by decide),last',value,k,eq⟩
  | succ rem ih =>
    have lt : j < (chars x first count).length := by omega
    obtain ⟨g,q,b,le,fq,hq,test,kq,xq⟩ := guard h span (gas+9*rem+9)
    rw [dest,ite_eq_left lt] at hq
    obtain ⟨a,rfl⟩ := splitGas g 5
    obtain ⟨d,e,fd,hd,new,kd,xd⟩ := copy hq test lt a
    obtain ⟨p,rfl⟩ := splitGas a (9*rem+4)
    obtain ⟨l,t,u,le',ft,last',value,kt,xt⟩ := ih hd new (by omega) p
    rw [show gas+9*(rem+1)+4 = gas+9*rem+9+4 by omega]
    rw [←Nat.add_assoc p (9*rem) 4] at xd
    exact ⟨l,t,u,by omega,((fq.weaken (by decide)).trans fd).trans ft,last',value,(kq.trans kd).trans kt,
      xq.trans (xd.trans xt)⟩

theorem result (h : At (n+1) textpc%L.substringEnd s m)
    (span : Span n i x first count (chars x first count).length s m.data) (gas : Nat) :
    ∃ u, At (n+1) textpc%L.functionDone s u ∧ Kept n m.data u.data ∧
      ValueAt n (n+1) s u.data (.str (((x.drop (first-1)).take count).copy)) ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have small := span.small
  have len : (chars x first count).length < 256 := by have := span.amount;rw [length];omega
  have size : CPU.byte (s.get .X3) = (chars x first count).length.toUInt8 := by
    rw [span.index,←widen _ len]
    exact (by decide +kernel : ∀ b : UInt8, CPU.byte (CPU.widen b) = b) _
  obtain ⟨a,ha,stored,ka,mem,xa⟩ := h.field (j := 0) small (by decide) span.slot.base .X3 size (gas+1)
  have pre := span.copied
  rw [List.take_length] at pre
  have copied := pre.finish small len mem
  have str : StringAt a.data (.ofNat 64 n) (String.ofList (chars x first count)) := by
    refine ⟨by rw [BitVec.toNat_ofNat];omega,by simpa using len,?_,?_,?_⟩
    · intro ch inList
      rw [String.toList_ofList] at inList
      exact span.src.bytes ch (List.mem_of_mem_drop (List.mem_of_mem_take inList))
    · simpa [HasByte,ptr,address] using stored
    · intro j bound
      simp only [Variables.chars,String.toList_ofList,List.length_map] at bound
      simp only [Variables.chars,String.toList_ofList,List.getElem_map]
      exact copied j bound
  obtain ⟨u,last',ku,eq⟩ := ha.step (textstep%L.substringEnd_4 s) gas
  rw [slice]
  refine ⟨u,last',ka.trans (.upper ku),⟨Returned.str span.slot.tag ?_,fun _ _ => ?_⟩,xa.trans eq⟩
  · rw [span.slot.idx];exact str.keep ku
  · rw [span.slot.idx,BitVec.toNat_ofNat];omega

/-! Reload the saved source and start, allocate a fresh destination, and read the original length. -/

verify_text L.substringLength_4 .. L.substringLength_8
verify_text L.substringLength_16 .. L.substringLength_16

abbrev changes : List XReg := [.X3,.X22,.X21,.X20,.X19] ++ Temps.allocated

theorem init (h : Top w env shadow r loc lines last target (withFirst c i x first)
    n xs textpc%L.substringLength s m)
    (bounds : ∀ j str, (j,str) ∈ st.saved → j.toNat < st.floor)
    (pos : 0 < first) (lo : first ≤ 255) (size : count ≤ 255)
    (reg : s.get .X17 = BitVec.ofNat 64 count) (gas : Nat) :
    ∃ t u, Frame s t changes ∧ At (n+1) textpc%L.substringByte t u ∧
      Span n i x first count 0 t u.data ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+15) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨index,h₁⟩ := Calls.retrieve h
  obtain ⟨slot,h₂⟩ := Calls.retrieve h₁
  obtain ⟨older,src,top⟩ := release (st := c.stack) bounds h₂
  have small : n < 256 := by have := h.capacity;omega
  obtain ⟨a,ha,ka,xa⟩ := Calls.two h.machine (p := c.p) (Space.live top) .X19 .X20 40 slot index (gas+14)
  let q := (s.put .X19 (address i)).put .X20 (.ofNat 64 first)
  let y := q.put .X21 (q.get .X17)
  have fy : Frame s y changes := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  obtain ⟨b,hb,kb,xb⟩ := ha.step (textstep%L.substringLength_4 q) (gas+13)
  obtain ⟨v,d,fv,hd,idx,base,tag,_,kd,xd⟩ :=
    Temps.call hb small (dst := textpc%L.substringLength_12) (textstep%L.substringLength_8 y) (gas+2)
  have k := (Kept.upper (ka.trans kb)).trans kd
  have here := k.string older src
  have addr : v.get .X19 = address i := by
    rw [fv.reg _ (by decide)]
    simp [q,get_put]
  have read : Mem.loadBytes d.data.dmem (CPU.val d.data .X19) 1 = some [x.length.toUInt8] := by
    rw [show CPU.val d.data .X19 = address i from (hd.rep.state.data.vars .X19).trans addr]
    exact here.length
  have act := Block.byteLoad (pc := textpc%L.substringLength_12) .X22 .X19 read
  obtain ⟨e,he,ke,xe⟩ := hd.assign act (gas+1)
  let z := v.put .X22 (CPU.widen x.length.toUInt8)
  let t := z.put .X3 0
  have ft : Frame v t [.X3,.X22] := (Frame.refl.put (by decide)).put (by decide)
  obtain ⟨u,last',ku,eq⟩ := he.step (textstep%L.substringLength_16 z) gas
  have all : Frame s t changes := (fy.trans (fv.weaken (by decide))).trans (ft.weaken (by decide))
  refine ⟨t,u,all,last',⟨older,here.keep (ke.trans ku),small,
    (Literal.Slot.mk tag idx base).keep ft,pos,lo,size,Nat.zero_le _,by simp [Copied],
    (ft.reg _ (by decide)).trans addr,?_,?_,?_,?_⟩,
    k.trans (.upper (ke.trans ku)),xa.trans (xb.trans (xd.trans (xe.trans eq)))⟩
  · rw [ft.reg _ (by decide),fv.reg _ (by decide)];simp [q,get_put]
  · rw [ft.reg _ (by decide),fv.reg _ (by decide)];simp [q,get_put,reg]
  · simp [t,z,get_put,widen _ src.short]
  · simp [t,get_put]

/-! Connect the three string operands to the checked copy loop and the common function epilogue. -/

def Ordered (st : Stack) := ∀ (j : Word) (str : String), (j,str) ∈ st.saved → j.toNat < st.floor

theorem finishCall (repair : Correction P) (pending : Spec.Pending) (k : Success) (used : Consumed zs xs)
    (h : Top w env shadow r loc lines last target (withFirst c i x first)
      n xs textpc%L.substringLength s m)
    (bounds : Ordered st) (pos : 0 < first) (lo : first ≤ 255) (size : count ≤ 255)
    (reg : s.get .X17 = BitVec.ofNat 64 count) (enough : budget st xs ≤ gas)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (close (.str (((x.drop (first-1)).take count).copy)) (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  let len := (chars x first count).length
  have max : len ≤ 255 := by unfold len;rw [length];omega
  have room := enough
  unfold budget at room
  obtain ⟨l,rfl⟩ := splitGas gas (9*len+19)
  obtain ⟨q,a,fq,hq,span,kq,xq⟩ := init h bounds pos lo size reg (l+9*len+4)
  obtain ⟨g,t,b,le,ft,last',value,kt,xt⟩ := loop hq span len (by simp [len]) l
  obtain ⟨p,rfl⟩ := splitGas g 2
  obtain ⟨u,after,ku,val,eq⟩ := result last' value p
  have top := (release (st := c.stack) bounds (Calls.retrieve (Calls.retrieve h).2).2).2.2
  have fr := fq.trans (ft.weaken (by decide))
  have waiting := Waiting.ofTop top fr after ((kq.trans kt).trans ku) (by omega) (by omega)
  rw [←Nat.add_assoc l (9*len) 19,xq,xt,eq]
  exact finish repair pending k used waiting (val.weaken top.stack.floor) (by omega) cont

end Mid
end Builtin
end GWBasic.Proofs.Text.Expression
