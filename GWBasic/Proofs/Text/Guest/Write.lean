import GWBasic.Proofs.Text.Guest.Cells
import GWBasic.Proofs.Text.HighStore

namespace GWBasic.Proofs.Text.Guest

open Core AArch64 Interactive
open Kraken.AArch64 (MachineData)

variable {d e : MachineData} {n i j a k : Nat} {b : UInt8} {xs ys : Rows}

/-! A guest write replaces an existing slot or appends a previously unseen address. -/

def erase (a : Nat) (xs : Rows) := xs.filter (fun x => x.1 != a)

def put (a : Nat) (b : UInt8) (xs : Rows) := (a,b) :: erase a xs

theorem uniquePut (h : Guest xs d) : ((put a b xs).map Prod.fst).Nodup := by
  rw [put,List.map_cons,List.nodup_cons]
  refine ⟨?_,h.unique.sublist (List.Sublist.map _ List.filter_sublist)⟩
  intro mem
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
  exact (bne_iff_ne.mp (List.mem_filter.mp hp).2) eq

theorem absent (miss : xs.lookup a = none) : erase a xs = xs :=
  List.filter_eq_self.mpr fun p mem =>
    bne_iff_ne.mpr (Ne.symm (bne_iff_ne.mp (List.lookup_eq_none_iff.mp miss p mem)))

theorem perm (p : xs.Perm ys) : (put a b xs).Perm (put a b ys) :=
  .cons _ (p.filter _)

theorem replace (h : (xs.map Prod.fst).Nodup) (lt : i < xs.length)
    (key : xs[i].1 = a) : (put a b xs).Perm (xs.set i (a,b)) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons p xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    cases i with
    | zero =>
      have eq : p.1 = a := key
      have all : erase a xs = xs := by
        apply List.filter_eq_self.mpr
        intro q mem
        exact bne_iff_ne.mpr fun e => h.1 (List.mem_map.mpr ⟨q,mem,e.trans eq.symm⟩)
      rw [put,erase,List.filter_cons,ite_eq_right (by simp [eq]),show xs.filter (fun x => x.1 != a) = xs from all]
      exact List.Perm.refl _
    | succ i =>
      have lt' : i < xs.length := by simpa using lt
      have key' : xs[i].1 = a := key
      have ne : p.1 ≠ a := fun e => h.1 (List.mem_map.mpr ⟨_,List.getElem_mem lt',key'.trans e.symm⟩)
      have step := ih h.2 lt' key'
      rw [put,erase,List.filter_cons,ite_eq_left (bne_iff_ne.mpr ne),List.set_cons_succ]
      exact (List.Perm.swap _ _ _).trans (.cons p step)

theorem Cell.keyEq {c : UInt8} (h : Cell d i a b) (other : Cell d i k c) : a = k := by
  have eq := Option.some.inj (h.2.1.symm.trans other.2.1)
  have decode (v : BitVec 32) : BitVec.ofBytes 32 (v.toBytes 4) = v := BitVec.ofInt_ofBytes_toBytes 32 4 rfl v
  have val := congrArg (BitVec.ofBytes 32) eq
  rw [decode,decode,←BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at val
  have := h.1
  have := other.1
  omega

/-! The order of hardware slots is independent of the order of the association list. -/

structure Change (d e : MachineData) (i a : Nat) (b : UInt8) : Prop where
  value : Cell e i a b
  kept : ∀ {j k v}, j < 512 → j ≠ i → Cell d j k v → Cell e j k v

theorem updated (h : Guest xs d) (perm : (put a b xs).Perm ys)
    (len : ys.length ≤ 512) (count : HasWord e 66032 ys.length) (buf : Cells e 0 ys) :
    Guest (put a b xs) e := by
  refine ⟨by rw [perm.length_eq];exact len,uniquePut h,by rw [perm.length_eq];exact count,
    ys,perm,?_⟩
  intro j hj
  have item := buf j hj
  rw [Nat.zero_add] at item
  refine ⟨item.1,item.2.1,?_⟩
  rw [BitVec.ofNat_add]
  exact item.2.2

theorem replaced {old : UInt8} (h : Guest xs d) (lt : i < xs.length)
    (slot : Cell d i a old) (change : Change d e i a b) (count : HasWord e 66032 xs.length) :
    Guest (put a b xs) e := by
  obtain ⟨ys,p,buf⟩ := cells h
  have li : i < ys.length := by rwa [←p.length_eq]
  have atI := buf i li
  rw [Nat.zero_add] at atI
  have equal := atI.keyEq slot
  have nodup := (p.map Prod.fst).nodup_iff.mp h.unique
  have order := (perm p).trans (replace (b:=b) nodup li equal)
  apply updated h order
  · rw [List.length_set,←p.length_eq];exact h.length
  · rw [List.length_set,←p.length_eq];exact count
  intro j hj
  rw [Nat.zero_add,List.getElem_set]
  rw [List.length_set] at hj
  by_cases same : i = j
  · subst j;rw [ite_eq_left rfl];exact change.value
  rw [ite_eq_right same]
  have cell := buf j hj
  rw [Nat.zero_add] at cell
  exact change.kept (by have := h.length;have := p.length_eq;omega) (Ne.symm same) cell

theorem appended (h : Guest xs d) (lt : xs.length < 512) (miss : xs.lookup a = none)
    (change : Change d e xs.length a b) (count : HasWord e 66032 (xs.length+1)) :
    Guest (put a b xs) e := by
  obtain ⟨ys,p,buf⟩ := cells h
  have order : (put a b xs).Perm (ys++[(a,b)]) := by
    rw [put,absent miss]
    exact (List.Perm.cons _ p).trans (List.perm_append_comm (l₁:=[(a,b)]) (l₂:=ys))
  apply updated h order
  · rw [List.length_append,←p.length_eq];exact lt
  · rw [List.length_append,←p.length_eq];exact count
  intro j hj
  rw [Nat.zero_add]
  by_cases prev : j < ys.length
  · rw [List.getElem_append_left prev]
    have cell := buf j prev
    rw [Nat.zero_add] at cell
    exact change.kept (by have := p.length_eq;omega) (by have := p.length_eq;omega) cell
  rw [List.length_append,List.length_singleton] at hj
  have final : j = ys.length := by omega
  subst j
  rw [List.getElem_append_right (Nat.le_refl _)]
  simpa [p.length_eq] using change.value

/-! The guest table and its count lie above all interpreter state words. -/

section
open High (Mapped writeByte storeBytes)

variable {f : MachineData} {p q : Word} {bs : List UInt8}

structure Kept (d e : MachineData) : Prop where
  stack : e.regs.SP = d.regs.SP
  base : e.regs.X26 = d.regs.X26
  mapped : ∀ q, Mapped d q → Mapped e q
  below : ∀ (q : Word) (n : Nat), q.toNat+n ≤ 66032 →
    Mem.loadBytes e.dmem q n = Mem.loadBytes d.dmem q n

theorem Kept.trans (h : Kept d e) (g : Kept e f) : Kept d f :=
  ⟨g.stack.trans h.stack,g.base.trans h.base,fun q hq => g.mapped q (h.mapped q hq),
    fun q n hi => (g.below q n hi).trans (h.below q n hi)⟩

theorem kept (d : MachineData) (p : Word) (bs : List UInt8)
    (lo : 66032 ≤ p.toNat) (hi : p.toNat+bs.length ≤ 2^64) : Kept d (storeBytes d p bs) :=
  ⟨rfl,rfl,fun _ mapped => mapped.store _ _,
    fun _ _ h => High.otherBytes _ _ _ hi (by omega) (.inr (by omega))⟩

theorem ptr_eq (h : i < 512) : (ptr i).toNat = 139264+8*i := by
  rw [ptr,BitVec.toNat_ofNat];omega

theorem byte_eq (h : i < 512) : (ptr i+4).toNat = 139264+8*i+4 := by
  rw [BitVec.toNat_add,ptr_eq h,show (4 : Word).toNat = 4 from rfl];omega

theorem Cell.outside (h : Cell d j k b) (hi : j < 512) (lt : p.toNat+bs.length ≤ 2^64)
    (sep : p.toNat+bs.length ≤ 139264+8*j ∨ 139264+8*j+5 ≤ p.toNat) :
    Cell (storeBytes d p bs) j k b := by
  have := ptr_eq hi
  have := byte_eq hi
  exact ⟨h.1,(High.otherBytes _ _ _ lt (by omega) (by omega)).trans h.2.1,
    (High.otherBytes _ _ _ lt (by omega) (by omega)).trans h.2.2⟩

def inc (d : MachineData) (i : Nat) := High.write d 66032 (.ofNat 64 (i+1))
def newKey (d : MachineData) (i a : Nat) := storeBytes d (ptr i) ((BitVec.ofNat 32 a).toBytes 4)
def record (d : MachineData) (i a : Nat) := newKey (inc d i) i a
def setByte (d : MachineData) (i : Nat) (b : UInt8) := writeByte d (ptr i+4) b

theorem keptCount : Kept d (inc d i) :=
  kept d 66032 ((BitVec.ofNat 64 (i+1)).toBytes 8) (by decide)
    (by change 66032+8 ≤ 2^64;decide)

theorem keptKey (hi : i < 512) : Kept d (newKey d i a) := by
  have := ptr_eq hi
  exact kept d (ptr i) ((BitVec.ofNat 32 a).toBytes 4) (by omega)
    (by change (ptr i).toNat + 4 ≤ 2^64;omega)

theorem keptByte (hi : i < 512) : Kept d (setByte d i b) := by
  have := byte_eq hi
  exact kept d (ptr i+4) [b] (by omega) (by simp;omega)

end

/-! Read back a new or updated guest byte and prove that every other slot survives. -/

variable {p : Word} {bs : List UInt8}

abbrev Stored (d : MachineData) (i a : Nat) :=
  Mem.loadBytes d.dmem (ptr i) 4 = some ((BitVec.ofNat 32 a).toBytes 4)

theorem writeCell (hi : i < 512) (lt : a < 1048576) (key : Stored d i a) :
    Change d (setByte d i b) i a b := by
  have pos := ptr_eq hi
  have endPos := byte_eq hi
  refine ⟨⟨lt,(High.apart _ _ _ (by omega) (.inr (by omega))).trans key,High.getByte ..⟩,?_⟩
  intro j k v hj ne cell
  exact cell.outside (p:=ptr i+4) (bs:=[b]) hj (by simp;omega) (by simp;omega)

theorem writeRecord (hi : i < 512) (lt : a < 1048576) :
    Change d (setByte (record d i a) i b) i a b := by
  have key : Stored (record d i a) i a :=
    High.readBytes (inc d i) (ptr i) ((BitVec.ofNat 32 a).toBytes 4)
      (by change 4 ≤ 2^64;decide)
  have change := writeCell (b:=b) hi lt key
  refine ⟨change.value,?_⟩
  intro j k v hj ne cell
  apply change.kept hj ne
  have old : Cell (inc d i) j k v :=
    cell.outside (p:=66032) (bs:=(BitVec.ofNat 64 (i+1)).toBytes 8) hj
      (by change 66032+8 ≤ 2^64;decide) (.inl (by change 66032+8 ≤ _;omega))
  have pos := ptr_eq hi
  exact old.outside (p:=ptr i) (bs:=(BitVec.ofNat 32 a).toBytes 4) hj
    (by change (ptr i).toNat+4 ≤ 2^64;omega)
    (by change (ptr i).toNat+4 ≤ 139264+8*j ∨ _;omega)

theorem keepCount (hi : i < 512) (count : HasWord d 66032 n) :
    HasWord (setByte d i b) 66032 n := by
  have := byte_eq hi
  exact (High.apart _ _ _ (by decide) (.inr (by change 66032+8 ≤ _;omega))).trans count

theorem newCount (hi : i < 512) : HasWord (record d i a) 66032 (i+1) := by
  have := ptr_eq hi
  exact (High.otherBytes _ ((BitVec.ofNat 32 a).toBytes 4) _
    (by change (ptr i).toNat+4 ≤ 2^64;omega) (by decide) (.inr (by change 66032+8 ≤ _;omega))).trans
      (High.read d 66032 (.ofNat 64 (i+1)))

end GWBasic.Proofs.Text.Guest
