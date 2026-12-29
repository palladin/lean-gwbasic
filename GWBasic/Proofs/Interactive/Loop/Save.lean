import GWBasic.Proofs.Interactive.Loop.Push
import GWBasic.Proofs.Interactive.Loop.Fields

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value NumericType)
open Packed Arithmetic
open Stack (base)
open Assignment (name)

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop : Nat} {xs : Code}
  {v : Value} {i : Nat} {j : Fin 26} {kind : NumericType} {u : CPU.State} {start bound : Value}

/-- The two four-byte slots in the new frame are disjoint from the
saved cursor, tag, width and direction. -/
private theorem data (block : Block m u i j kind v) (fit : i+24 ≤ 496)
    (w : Writes u t (i+16) (valueBytes (storageValue v)) storeRegs)
    (narrow : kind ≠ .double) (first : At m 880 start) (lim : At m (i+8) bound)
    (x : start.kind = kind) (y : bound.kind = kind) (z : v.kind = kind) :
    Data ⟨name j kind,start,bound,v⟩ t i j kind := by
  obtain ⟨tag,len,sign⟩ := block.fieldsAt fit
  have short := narrowBytes narrow
  have l1 := (span start).trans (congrArg bytes x)
  have l2 := (span bound).trans (congrArg bytes y)
  have l3 := (span v).trans (congrArg bytes z)
  have ok : i+16+(valueBytes (storageValue v)).length ≤ 65536 := by omega
  have fs := block.keep fit first (.inr ⟨by decide,by omega⟩)
  have bs := block.keep fit lim (.inl ⟨Nat.le_refl _,by omega⟩)
  have fs' := w.preserve ok fs (by omega) (.inr (by omega))
  have bs' := w.preserve ok bs (by omega) (.inl (by omega))
  exact ⟨x,fs',
    w.preserve ok tag (by simp <;> omega) (.inl (by simp <;> omega)),fun _ _ =>
      ⟨rfl,narrow,y,z,w.preserve ok len (by simp <;> omega) (.inl (by simp <;> omega)),
        bs',
        w.preserve ok sign (by simp <;> omega) (.inl (by simp)),w.bytes ok⟩⟩

private theorem writeStep (h : Status s p stop m) (cur : Cursor stop xs m)
    (src : Reach xs) (edge : Boundary xs p.body)
    (narrow : kind ≠ .double) (first : At m 880 start) (lim : At m (base s.stack.length+8) bound)
    (x : start.kind = kind) (y : bound.kind = kind) (z : v.kind = kind)
    (ptr : m.get .X8 = .ofNat 64 (base s.stack.length))
    (dest : m.get .X2 = .ofNat 64 (slot j kind)) (val : Holds m v)
    (space : s.stack.length < Spec.frameLimit) (lo : reserve p+128 ≤ gas) :
    Sim (launch p s ⟨name j kind,start,bound,v⟩) (exec gas pc%L.saveStride_4 m) := by
  have fit := room space
  obtain ⟨l,rfl⟩ := splitGas gas 11
  obtain ⟨b,a,u,step,wb,wa,wu⟩ := fields ptr fit dest val z l
  have block : Block m u (base s.stack.length) j kind v := ⟨b,a,wb,wa,wu⟩
  obtain ⟨hu,cu⟩ := block.status fit h cur
  let t := u.put .X19 (u.get .X8+16)
  have ft : Frame u t [.X19] := Frame.refl.put (by decide)
  obtain ⟨k,rfl⟩ := splitGas l 2
  obtain ⟨q,rfl⟩ := splitGas k 80
  have pos : t.get .X19 = .ofNat 64 (base s.stack.length + 16) := by
    rw [show t.get .X19 = u.get .X8 + 16 by simp [t,get_put],
      block.reg _ (by decide),ptr,BitVec.ofNat_add]; rfl
  have short := narrowBytes narrow
  obtain ⟨g,r,left,run,w⟩ := writeAt pos ((block.held val).frame ft)
    (by rw [z]; omega) pc%L.saveStride_56 q
  have wr : Writes u r _ _ storeRegs := w.before (ft.weaken (by decide))
  obtain ⟨hr,cr⟩ := scratch hu cu wr (.inl ⟨by omega,by rw [span,z]; omega⟩)
  change exec _ _ (t.put .X30 pc%L.saveStride_56) = _ at run
  rw [step,more (step%L.saveStride_48 _),more (step%L.saveStride_52 _),run]
  exact push hr cr src edge (data block fit wr narrow first lim x y z)
    ((wr.reg _ (by decide)).trans ((block.reg _ (by decide)).trans ptr))
    ((wr.reg _ (by decide)).trans ((block.reg _ (by decide)).trans dest))
    space (by omega)

theorem saveStride (h : Status s p stop m) (cur : Cursor stop xs m)
    (src : Reach xs) (edge : Boundary xs p.body)
    (narrow : kind ≠ .double) (first : At m 880 start) (lim : At m (base s.stack.length+8) bound)
    (x : start.kind = kind) (y : bound.kind = kind) (z : v.kind = kind)
    (dest : m.get .X2 = .ofNat 64 (slot j kind)) (val : Holds m v)
    (space : s.stack.length < Spec.frameLimit) (lo : reserve p+136 ≤ gas) :
    Sim (launch p s ⟨name j kind,start,bound,v⟩) (exec gas pc%L.saveStride m) := by
  obtain ⟨k,rfl⟩ := splitGas gas 1
  obtain ⟨l,rfl⟩ := splitGas k 7
  obtain ⟨g,t,left,run,ft,ptr⟩ := available h.active.frames pc%L.saveStride_4 l
  rw [ite_eq_right (Nat.not_le.mpr space)] at run
  change exec _ _ (m.put .X30 pc%L.saveStride_4) = _ at run
  rw [more (step%L.saveStride _),run]
  exact writeStep (h.keep ft) (cur.keep ft) src edge narrow (first.same ft.mem) (lim.same ft.mem)
    x y z (ptr space) ((ft.reg _ (by decide)).trans dest) (val.frame ft) space (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
