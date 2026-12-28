import GWBasic.Proofs.Interactive.Print.Place
import GWBasic.Proofs.Interactive.Print.Write

namespace GWBasic.Proofs.Interactive.Entry.Flow.Printing

open GWBasic.Core GWBasic.AArch64
open Spec (Code spaces)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {cs : List Char}

theorem string (q : '"' ∉ cs) (close : Closing ys tail) (small : cs.length ≤ 255)
    (h : Status s p stop m) (cur : Cursor stop (.char '"' :: (chars cs ++ ys)) m) (gas : Nat) :
    let part := Spec.place s.column (Spec.expand (chars cs))
    ∃ g t, gas ≤ g ∧ exec (gas+59+15*cs.length+leading (packed tail)*6) pc%L.printString m =
      output (encoded part.1) (exec g pc%L.printFirst t) ∧
      Status {s with column := part.2} p stop t ∧ Cursor stop (spaces tail) t := by
  let str := Spec.expand (chars cs)
  obtain ⟨text,len,count⟩ := literal_bytes (cur.ok.tail.sub (List.subset_append_left _ _))
  have bytes : (encoded str).length = cs.length := by unfold str; rw [text]; exact count
  let limit := gas+4+leading (packed tail)*6+3
  obtain ⟨g,a,lo,scan,fa,last,width,span⟩ := measureString q close cur (limit+2+7*cs.length+1+38+1)
  obtain ⟨j,rfl⟩ : ∃ j, g = j+38+1 := ⟨g-39,by omega⟩
  have ctx := h.keep fa
  obtain ⟨k,b,low,pre,fb,col⟩ := beginItem ctx.active.width small ctx.active.column width pc%L.stringEnd_12 j
  change exec (j+38) pc%L.beginItem (a.put .X30 pc%L.stringEnd_12) = _ at pre
  obtain ⟨u,rfl⟩ : ∃ u, k = u+2+7*cs.length+1 := ⟨k-3-7*cs.length, by omega⟩
  obtain ⟨c,out,fc⟩ := write (span.keep fb) u
  rw [bytes] at out
  obtain ⟨i,rfl⟩ : ∃ i, u = i+4+leading (packed tail)*6+3 :=
    ⟨u-7-leading (packed tail)*6, by unfold limit at lo; omega⟩
  obtain ⟨l,t,enough,endAt,ft,next⟩ := skipClosing close ((last.keep fb).keep fc) i
  dsimp only
  rw [show gas+59+15*cs.length+leading (packed tail)*6 =
        limit+2+7*cs.length+1+38+1+10+8*cs.length by unfold limit; omega,
    scan, more (step%L.stringEnd_8 _), pre, more (step%L.stringEnd_12 _), out, endAt, (place _ _).1, (place _ _).2, len]
  exact ⟨l,t,by unfold limit at lo; omega,(output_append _ _ _).symm,
    ((ctx.col fb (after_bound ctx.active.width _) col).keep fc).keep ft,next⟩

private theorem literal_bound (shape : Reach (.char '"' :: (chars cs ++ ys))) :
    cs.length + weight ys < weight (.char '"' :: (chars cs ++ ys)) ∧ cs.length ≤ 255 := by
  have bound := shape.bound
  simp only [capacity,weight_cons,tokenWeight,weight_append,chars,weight_chars] at bound ⊢
  omega

theorem stringItem (ih : Loop n) (suppress : Bool) (h : Status s p stop m)
    (cur : Cursor stop (.char '"' :: xs) m) (shape : Reach (.char '"' :: xs))
    (length : (splitArgs (.char '"' :: xs)).1.length ≤ n+1)
    (lo : budget p (.char '"' :: xs) ≤ gas+13) :
    Sim (render s p (.char '"' :: xs) (n+1) suppress) (exec gas pc%L.printString m) := by
  obtain ⟨cs,ys,tail,rfl,q,close,rest⟩ := literal shape.shape.step
  obtain ⟨progress,small⟩ := literal_bound shape
  have used := consumed q close
  have reach : Reach tail := ⟨rest, Nat.le_trans (weight_le used.suffix) shape.bound⟩
  have cost : budget p (spaces tail) + 59 + 15*cs.length + leading (packed tail)*6 ≤ gas := by
    have := leading_size (cur.toBuffer.suffix used.suffix).ok
    have := size_le used.suffix
    have := weight_le close.suffix
    have := weight_le (show spaces tail <:+ tail from List.dropWhile_suffix _)
    unfold budget at *
    omega
  obtain ⟨j,rfl⟩ : ∃ j, gas = j+59+15*cs.length+leading (packed tail)*6 :=
    ⟨gas-59-15*cs.length-leading (packed tail)*6,by omega⟩
  obtain ⟨g,t,left,run,status,next⟩ := string q close small h cur j
  rw [quoted_render _ _ _ _ q close,run]
  exact Match.output _ (ih false status next reach.spaces (spaces_twice _)
    (by have := used.spaces.shorter; omega) (by omega))

end GWBasic.Proofs.Interactive.Entry.Flow.Printing
