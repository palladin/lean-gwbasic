import GWBasic.Proofs.Interactive.Loop.Prepared

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Value NumericType)
open Packed Arithmetic
open Stack (base tagOf)

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {stop : Nat} {xs : Code} {v : Value}
  {i : Nat} {j : Fin 26} {kind : NumericType} {a : Nat} {bs : List UInt8}

abbrev fieldsRegs : List XReg := [.X0,.X3,.X27]

private def putTag (m : CPU.State) (i : Nat) (v : Word) :=
  ((((m.put .X0 2).put .X3 (v/2)).put .X3 (v/2 - 255)).put .X27
    (.ofNat 64 i)).write (.ofNat 64 i) (CPU.byte (v/2 - 255))

private def putField (m : CPU.State) (i : Nat) (v : Word) :=
  ((m.put .X0 (.ofNat 64 i)).put .X27 (.ofNat 64 i)).write (.ofNat 64 i) (CPU.byte v)

private theorem updateField (m : CPU.State) (i : Nat) (v : Word) :
    Writes m (putField m i v) i [CPU.byte v] fieldsRegs := by
  apply Writes.before (Writes.byte _)
  keep_registers

both_images
verify_pc L.saveStride .. L.saveStride_52

theorem fields (ptr : m.get .X8 = .ofNat 64 i) (fit : i+24 ≤ 496)
    (pos : m.get .X2 = .ofNat 64 (slot j kind)) (val : Holds m v)
    (typed : v.kind = kind) (gas : Nat) :
    ∃ b u t, exec (gas+11) pc%L.saveStride_4 m = exec gas pc%L.saveStride_48 t ∧
      Writes m b i [tagOf j kind] fieldsRegs ∧
      Writes b u (i+1) [(bytes kind).toUInt8] fieldsRegs ∧
      Writes u t (i+15) [if v.negative then 1 else 0] fieldsRegs := by
  let addr := BitVec.ofNat 64 (slot j kind)
  let b := putTag m i addr
  let u := putField b (i+1) (width kind)
  let t := putField u (i+15) (signWord v.negative)
  have encoded : ∀ l : Fin 26, CPU.byte (BitVec.ofNat 64 (slot l kind) / 2 - 255) =
      tagOf l kind := by cases kind <;> decide +kernel
  refine ⟨b,u,t,?_,?_,?_,?_⟩
  · loop_pc L.saveStride_4 .. L.saveStride_44
    simp only [t,u,b,addr,putTag,putField,get_put,get_write,ite_true,reduceCtorEq,ite_false,
      ptr,pos,val.width_eq,val.1,typed,show (1 : Word) = 1#64 by rfl,
      show (15 : Word) = 15#64 by rfl,← BitVec.ofNat_add,small_mask (by omega : i < 65536),
      small_mask (by omega : i+1 < 65536),small_mask (by omega : i+15 < 65536)]
  · rw [← encoded]
    unfold b putTag addr
    apply Writes.before (Writes.byte _)
    keep_registers
  · rw [show (bytes kind).toUInt8 = CPU.byte (width kind) by cases kind <;> rfl]
    exact updateField _ _ _
  rw [show (if v.negative then 1 else 0 : UInt8) = CPU.byte (signWord v.negative) by
    cases v.negative <;> rfl]
  exact updateField _ _ _

end_images

theorem heldFields (w : Writes m t i bs fieldsRegs) (val : Holds m v) : Holds t v := by
  have fr : Frame m {t with mem := m.mem} fieldsRegs := ⟨rfl,w.reg⟩
  have out := val.frame fr
  cases v with
  | integer => exact out
  | single | double => exact ⟨out.1,out.2.code,out.2.exponent,out.2.mantissa⟩

abbrev signByte (v : Value) : UInt8 := if v.negative then 1 else 0

def Block (m t : CPU.State) (i : Nat) (j : Fin 26) (kind : NumericType) (v : Value) :=
  ∃ b u, Writes m b i [tagOf j kind] fieldsRegs ∧
    Writes b u (i+1) [(bytes kind).toUInt8] fieldsRegs ∧
    Writes u t (i+15) [signByte v] fieldsRegs

theorem Block.reg (r : XReg) (free : r ∉ fieldsRegs) (block : Block m t i j kind v) :
    t.get r = m.get r := by
  obtain ⟨b,u,x,y,z⟩ := block
  exact (z.reg _ free).trans ((y.reg _ free).trans (x.reg _ free))

theorem Block.keep (block : Block m t i j kind v) (fit : i+24 ≤ 496) (mem : bytesAt m a bs)
    (whereAt : i+8 ≤ a ∧ a+bs.length ≤ i+12 ∨ 880 ≤ a ∧ a+bs.length ≤ 888) :
    bytesAt t a bs := by
  obtain ⟨b,u,x,y,z⟩ := block
  apply z.preserve (by simp <;> omega) _ (by omega) (by simp <;> omega)
  apply y.preserve (by simp <;> omega) _ (by omega) (by simp <;> omega)
  exact x.preserve (by simp <;> omega) mem (by omega) (by simp <;> omega)

theorem Block.status (block : Block m t (base s.stack.length) j kind v)
    (fit : base s.stack.length+24 ≤ 496) (h : Status s p stop m)
    (cur : Cursor stop xs m) : Status s p stop t ∧ Cursor stop xs t := by
  obtain ⟨b,u,x,y,z⟩ := block
  obtain ⟨hb,cb⟩ := scratch h cur x (.inl ⟨Nat.le_refl _,by simp; omega⟩)
  obtain ⟨hu,cu⟩ := scratch hb cb y (.inl ⟨by omega,by simp; omega⟩)
  exact scratch hu cu z (.inl ⟨by omega,by simp; omega⟩)

theorem Block.held (block : Block m t i j kind v) (val : Holds m v) : Holds t v := by
  obtain ⟨b,u,x,y,z⟩ := block
  exact heldFields z (heldFields y (heldFields x val))

theorem Block.fieldsAt (block : Block m t i j kind v) (fit : i+24 ≤ 496) :
    bytesAt t i [tagOf j kind] ∧ bytesAt t (i+1) [(bytes kind).toUInt8] ∧
    bytesAt t (i+15) [signByte v] := by
  obtain ⟨b,u,x,y,z⟩ := block
  refine ⟨?_,?_,z.bytes (by simp <;> omega)⟩
  · apply z.preserve (by simp <;> omega) _ (by simp <;> omega) (by simp <;> omega)
    exact y.preserve (by simp <;> omega) (x.bytes (by simp <;> omega)) (by simp <;> omega) (by simp)
  exact z.preserve (by simp <;> omega) (y.bytes (by simp <;> omega)) (by simp <;> omega) (by simp)

open Assignment (name)
variable {u : CPU.State} {start bound : Value}

/-- The two four-byte slots in the new frame are disjoint from the
saved cursor, tag, width and direction. -/
theorem Block.data (block : Block m u i j kind v) (fit : i+24 ≤ 496)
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

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
