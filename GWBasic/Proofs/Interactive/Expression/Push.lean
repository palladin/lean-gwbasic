import GWBasic.Proofs.Interactive.Expression.ReadOperator

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Op Value)
open Packed

variable {m t : CPU.State} {gas stop : Nat} {xs tail : Code} {v : Value} {st : Stack} {op : Op}

private theorem keepCursor {start : Nat} {bs : List UInt8} {rs : List XReg}
    (c : Cursor stop xs m) (write : Writes m t start bs rs)
    (lo : 64000 ≤ start) (fit : start + bs.length ≤ 65536)
    (ptr : XReg.X4 ∉ rs := by decide) (first : XReg.X1 ∉ rs := by decide) :
    Cursor stop xs t := by
  refine ⟨c.toBuffer.preserve ?_,
    (write.reg _ ptr).trans c.ptr,(write.reg _ first).trans c.val⟩
  intro i ds buf low high
  exact write.preserve fit buf (by omega) (.inl (by omega))

/-- Saving a frame changes memory only above the source and the
earlier operators. Reading the signs leaves X19 at the width byte. -/
theorem pushOperator : Push := by
  intro s p stop st xs m gas budget v n op tail h val _ level _ found space lo
  obtain ⟨eq,short,ys,signs,rest⟩ := readSymbols h.cur.ok found
  subst n
  have priorityCode : incoming (head xs) = CPU.widen (priority op) := by
    cases signs with
    | first _ prio _ => rw [head_cons]; exact prio
  let i := 64000 + st.ops.length
  have low : 64000 ≤ i := Nat.le_add_right _ _
  have bound := Packed.size_le v.kind
  unfold capacity at space
  have fit : i + bytes v.kind + 3 ≤ 65536 := by unfold i; omega
  obtain ⟨a,rfl⟩ := splitGas gas 39
  obtain ⟨b,t,fuel,run,ctx,out,prio⟩ := preparePush h val level priorityCode a
  obtain ⟨j,rfl⟩ := splitGas b 84
  obtain ⟨k,u,left,step,wr,ptr⟩ := writeFrame out ctx.saved.top fit j
  have cur := keepCursor ctx.cur wr low (by simp [payload_length]; omega)
  obtain ⟨g,z,le,read,fr,oper,after,shape,free,used⟩ := readOperator cur
    ((wr.reg _ (by decide)).trans prio) signs ctx.shape (by omega : budget + cost xs ≤ k)
  obtain ⟨g',rfl⟩ := splitGas g 12
  obtain ⟨w,save,tags,top,init⟩ := pushInfix ((fr.reg _ (by decide)).trans ptr)
    fit oper ((fr.reg _ (by decide)).trans ((wr.reg _ (by decide)).trans prio)) g'
  have cursor := keepCursor after tags (by omega) (by simp; omega)
  have all : Writes t w i (pending v op) savedRegs := by
    have front : Writes t z i (payload v ++ [(bytes v.kind).toUInt8]) savedRegs :=
      (wr.weaken (by decide)).after (fr.weaken (by decide))
    rw [pending,show [(bytes v.kind).toUInt8,byte op,priority op] =
        [(bytes v.kind).toUInt8] ++ [byte op,priority op] from rfl,← List.append_assoc]
    apply front.join
    rw [List.length_append,payload_length,List.length_singleton,← Nat.add_assoc]
    exact tags.weaken (by decide)
  have fits : i + (pending v op).length ≤ 65536 := by rw [pending_length]; omega
  have fw : Frame {t with mem := fill t.mem i (pending v op)} w savedRegs := ⟨all.mem,all.reg⟩
  have state := (statusFill ctx.status low fits).keep fw
  have data : bytesAt w 64000 (st.ops ++ pending v op) :=
    bytesAt.append.mpr ⟨all.preserve fits ctx.saved.bytes (by unfold i at fits; omega)
      (.inl (Nat.le_refl _)),all.bytes fits⟩
  refine ⟨rfl,short,g',w,ys,used,rest,run.trans (step.trans (read.trans save)),
    ⟨state,cursor,shape,free,⟨data,?_,?_,(all.reg _ (by decide)).trans ctx.saved.dest,
      (all.reg _ (by decide)).trans ctx.saved.back⟩,?_⟩,init,by omega⟩
  · intro j bs mem hi
    exact all.preserve fits (ctx.saved.low mem hi) (by omega) (.inl (by omega))
  · rw [top]
    simp [Stack.save,pending_length,Nat.add_assoc]
  · have := used.weight
    simp only [Stack.save,List.length_append,pending_length,capacity]
    omega

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
