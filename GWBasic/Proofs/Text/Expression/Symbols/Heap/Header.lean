import GWBasic.Proofs.Text.Expression.Symbols.Heap.Byte

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put compared compared_ge compared_eq)
open Kraken.AArch64 (MachineState XReg)
open Statement (Fragment)
open Spec (Datum Symbol)
open Temps (At)

variable {s t : CPU.State} {m u : MachineState} {gas n a i j p last : Nat} {r : Fragment} {c : Char}
  {b : UInt8} {v : Datum} {sym : Symbol} {ix : List Nat} {bs : List UInt8} {dim : Bool}

namespace Heap

open Spec (Binding)
open Interactive.Entry (Writes get_write byte_widen)

variable {rows : List Binding} {ptr off : Nat}

/-! The descending zero-fill starts at the last byte, stops exactly at offset 56, and never overwrites the header. -/

verify_text L.zeroCell .. L.zeroCell
verify_text L.zeroCell_8 .. L.zeroCell_12

theorem clearOne (h : At n textpc%L.zeroCell s m)
    (base : s.get .X27 = .ofNat 64 p) (len : s.get .X16 = .ofNat 64 (56+j+1))
    (fit : p+56+j < 65536) (gas : Nat) :
    ∃ t u, Writes s t (p+56+j) [0] [.X16] ∧ At n (if j=0 then resolved else textpc%L.zeroCell) t u ∧
      CPU.PreservesUpper m.data u.data ∧ t.get .X16 = .ofNat 64 (56+j) ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,ha,ka,ea⟩ := h.step (textstep%L.zeroCell _) (gas+3)
  let v := s.put .X16 (s.get .X16 - 1)
  have f : Frame s v [.X16] := Frame.refl.put (by decide)
  have off : v.get .X16 = .ofNat 64 (56+j) := by
    unfold v
    rw [get_put,ite_eq_left rfl,len,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have addr : v.get .X27 + v.get .X16 = .ofNat 64 (p+56+j) := by
    rw [f.reg _ (by decide),base,off,Nat.add_assoc p 56,BitVec.ofNat_add p]
  obtain ⟨b,hb,kb,eb⟩ := clear ha addr fit (gas+2)
  obtain ⟨c,hc,kc,ec⟩ := hb.step (textstep%L.zeroCell_8 _) (gas+1)
  obtain ⟨u,last',ku,eu⟩ := hc.step (textstep%L.zeroCell_12 _) gas
  let z := v.write (.ofNat 64 (p+56+j)) 0
  let t := compared z .X16 56
  have cmp : t.equal = true ↔ j=0 := by
    unfold t z
    rw [compared_eq,beq_iff_eq,get_write,off,←BitVec.toNat_inj,BitVec.toNat_ofNat]
    change _ = 56 ↔ _
    omega
  have written : Writes s t (p+56+j) [0] [.X16] := ((Writes.byte 0).before f).after Frame.refl.cmp
  refine ⟨t,u,written,?_,ka.trans (kb.trans (kc.trans ku)),off,ea.trans (eb.trans (ec.trans eu))⟩
  by_cases eq : j=0
  · rw [ite_eq_left eq]
    rw [ite_eq_right (by simp;exact cmp.mpr eq)] at last'
    exact last'
  rw [ite_eq_right eq]
  rw [ite_eq_left (by simp;exact Bool.eq_false_iff.mpr (mt cmp.mp eq))] at last'
  exact last'

theorem zeros (h : At n textpc%L.zeroCell s m)
    (base : s.get .X27 = .ofNat 64 p) (len : s.get .X16 = .ofNat 64 (56+j))
    (pos : 0 < j) (fit : p+56+j ≤ 65536) (gas : Nat) :
    ∃ t u, Writes s t (p+56) (List.replicate j 0) [.X16] ∧ At n resolved t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4*j) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  induction j generalizing s m with
  | zero => omega
  | succ j ih =>
    rw [show gas+4*(j+1) = gas+4*j+4 by omega]
    obtain ⟨z,b,wz,hz,kz,count,ez⟩ := clearOne (j:=j) h base len (by omega) (gas+4*j)
    rw [ez]
    by_cases test : j=0
    · subst j
      rw [ite_eq_left rfl] at hz
      exact ⟨z,b,wz,hz,kz,rfl⟩
    rw [ite_eq_right test] at hz
    obtain ⟨t,u,wt,hu,ku,eu⟩ := ih hz ((wz.reg _ (by decide)).trans base) count (by omega) (by omega)
    rw [show List.replicate (j+1) (0:UInt8) = List.replicate j 0 ++ [0] by
      have eq := congrArg List.reverse (List.replicate_succ (n:=j) (a:=(0:UInt8)))
      simpa only [List.reverse_replicate,List.reverse_cons] using eq]
    refine ⟨t,u,Writes.snoc ?_ wt (by rw [List.length_replicate];omega),hu,kz.trans ku,eu⟩
    rw [List.length_replicate];exact wz

/-! Copy each identifier byte into the new header without disturbing the current program or input line. -/

verify_text L.saveLetter_8 .. L.saveLetter_20

abbrev copyRegs : List XReg := [.X0,.X3]
abbrev copied : Int64 := textpc%L.saveLetter_20

theorem copyOne (h : At n textpc%L.saveLetter s m)
    (src : s.get .X5 = .ofNat 64 ptr) (dest : s.get .X14 = .ofNat 64 p)
    (pos : s.get .X3 = .ofNat 64 i) (len : s.get .X8 = .ofNat 64 (i+1+j))
    (small : i+1+j ≤ 40) (lhs : ptr+i < 65536) (rhs : p+i < 65536)
    (value : s.read (.ofNat 64 (ptr+i)) = b) (gas : Nat) :
    ∃ t u, Writes s t (p+i) [b] copyRegs ∧ At n (if j=0 then copied else textpc%L.saveLetter) t u ∧
      CPU.PreservesUpper m.data u.data ∧ t.get .X3 = .ofNat 64 (i+1) ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨l,hl,kl,el⟩ := lowLoad (base:=.X5) (off:=.X3) (reg:=.X0) h
    (by rw [src,pos,BitVec.ofNat_add]) lhs value (gas+4)
  obtain ⟨r,hr,kr,er⟩ := indexed hl (base:=.X14) (off:=.X3) (reg:=.X0) (b:=b)
    (by simp [get_put,dest,pos,BitVec.ofNat_add]) rhs (by simp [get_put,byte_widen]) (gas+3)
  obtain ⟨v,hv,kv,ev⟩ := hr.step (textstep%L.saveLetter_8 _) (gas+2)
  obtain ⟨z,hz,kz,ez⟩ := hv.step (textstep%L.saveLetter_12 _) (gas+1)
  obtain ⟨u,last',ku,eu⟩ := hz.step (textstep%L.saveLetter_16 _) gas
  let a := (s.put .X0 (CPU.widen b)).write (.ofNat 64 (p+i)) b
  let q := a.put .X3 (a.get .X3 + 1)
  let t := compared q .X3 (q.get .X8 <<< (0:Nat))
  have written : Writes s t (p+i) [b] copyRegs := ((Writes.byte b).before
    (Frame.refl.put (by decide))).after (Frame.refl.put (by decide)).cmp
  have inc : q.get .X3 = .ofNat 64 (i+1) := by simp [q,a,get_put,get_write,pos,BitVec.ofNat_add]
  have cmp : t.ge = true ↔ j=0 := by
    have read : q.get .X8 = .ofNat 64 (i+1+j) := (written.reg _ (by decide)).trans len
    unfold t
    rw [compared_ge,inc,read,BitVec.shiftLeft_zero,decide_eq_true_eq,
      BitVec.le_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  refine ⟨t,u,written,?_,kl.trans (kr.trans (kv.trans (kz.trans ku))),inc,el.trans (er.trans (ev.trans (ez.trans eu)))⟩
  change At n (if !t.ge then textpc%L.saveLetter else copied) t u at last'
  by_cases eq : j=0
  · rw [ite_eq_left eq]
    rw [ite_eq_right (by simp;exact cmp.mpr eq)] at last'
    exact last'
  rw [ite_eq_right eq]
  rw [ite_eq_left (by simp;exact Bool.eq_false_iff.mpr (mt cmp.mp eq))] at last'
  exact last'

theorem copy (h : At n textpc%L.saveLetter s m)
    (src : s.get .X5 = .ofNat 64 ptr) (dest : s.get .X14 = .ofNat 64 p)
    (pos : s.get .X3 = .ofNat 64 i) (len : s.get .X8 = .ofNat 64 (i+bs.length))
    (small : i+bs.length ≤ 40) (nonempty : 0 < bs.length)
    (lhs : ptr+i+bs.length ≤ 65536) (rhs : p+i+bs.length ≤ 65536)
    (away : ptr+i+bs.length ≤ p+i ∨ p+i+bs.length ≤ ptr+i)
    (buf : bytesAt s (ptr+i) bs) (gas : Nat) :
    ∃ t u, Writes s t (p+i) bs copyRegs ∧ At n copied t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+5*bs.length) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  induction bs generalizing i s m with
  | nil => simp at nonempty
  | cons b bs ih =>
    rw [List.length_cons] at small len lhs rhs away ⊢
    obtain ⟨read,rest⟩ := bytesAt.cons.mp buf
    rw [show gas+5*(bs.length+1) = gas+5*bs.length+5 by omega]
    obtain ⟨v,z,wz,hz,kz,inc,ez⟩ := copyOne (j:=bs.length) h src dest pos
      (by rw [len,show i+(bs.length+1)=i+1+bs.length by omega]) (by omega)
      (by omega) (by omega) read (gas+5*bs.length)
    rw [ez]
    by_cases empty : bs.length = 0
    · rw [ite_eq_left empty] at hz
      rw [List.eq_nil_of_length_eq_zero empty]
      exact ⟨v,z,wz,hz,kz,rfl⟩
    rw [ite_eq_right empty] at hz
    have tail := wz.preserve (by simp;omega) rest (by omega) (by simp;omega)
    rw [Nat.add_assoc] at tail
    obtain ⟨t,u,wt,hu,ku,eu⟩ := ih hz ((wz.reg _ (by decide)).trans src) ((wz.reg _ (by decide)).trans dest)
      inc (by rw [wz.reg _ (by decide),len,show i+(bs.length+1)=i+1+bs.length by omega])
      (by omega) (by omega) (by omega) (by omega) (by omega) tail
    rw [←Nat.add_assoc] at wt
    exact ⟨t,u,wz.join wt,hu,kz.trans ku,eu⟩

/-! Write the predecessor pointer, type tag, rank, length and two extents. Byte five is unused padding. -/

def prefixBytes (sym : Symbol) (ix : List Nat) (rows : List Binding) :=
  littleEndian (Variables.address rows) 2 ++ [codeOf sym,ix.length.toUInt8,sym.name.length.toUInt8]

def dimensionsBytes (ix : List Nat) :=
  littleEndian (sub ix 0 + 1) 2 ++ littleEndian (sub ix 1 + 1) 2

theorem prefixLen : (prefixBytes sym ix rows).length = 5 := rfl
theorem dimsLen : (dimensionsBytes ix).length = 4 := rfl

theorem prefixStores (h : At n textpc%L.haveTop_24 s m)
    (q : Query ptr dim sym ix s) (lim : Indices ix) (len : sym.name.length ≤ 40)
    (base : s.get .X27 = .ofNat 64 p) (old : s.get .X22 = .ofNat 64 (Variables.address rows))
    (fit : p+10 ≤ 65536) (gas : Nat) :
    ∃ t u, Writes s t p (prefixBytes sym ix rows) [] ∧ At n textpc%L.haveTop_40 t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,l,wa,hl,kl,el⟩ := store16 h base .X22 0 (by omega) old (smaller rows) (gas+3)
  have addr := (wa.reg _ (by decide)).trans base
  have ty : CPU.byte (a.get .X15) = codeOf sym := by
    rw [wa.reg _ (by decide),q.kind,←widenCode,byte_widen]
  obtain ⟨b,hb,kb,eb⟩ := store8 hl addr .X15 2 (by omega) ty (gas+2)
  have rank : CPU.byte (a.get .X7) = ix.length.toUInt8 := by
    rw [wa.reg _ (by decide),q.rank,←fieldByte ix.length (by have := lim.1;omega),byte_widen]
  obtain ⟨c,hc,kc,ec⟩ := store8 hb addr .X7 3 (by omega) rank (gas+1)
  have length : CPU.byte (a.get .X8) = sym.name.length.toUInt8 := by
    rw [wa.reg _ (by decide),q.length,←fieldByte _ len,byte_widen]
  obtain ⟨u,last',ku,eu⟩ := store8 hc addr .X8 4 (by omega) length gas
  exact ⟨_,u,wa.join ((Writes.byte _).join ((Writes.byte _).join (Writes.byte _))),last',
    kl.trans (kb.trans (kc.trans ku)),el.trans (eb.trans (ec.trans eu))⟩

theorem storeDimensions (h : At n textpc%L.haveTop_40 s m) (amt : Amount sym ix s) (lim : Indices ix)
    (base : s.get .X27 = .ofNat 64 p) (fit : p+10 ≤ 65536) (gas : Nat) :
    ∃ t u, Writes s t (p+6) (dimensionsBytes ix) [] ∧ At n textpc%L.haveTop_48 t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,l,wa,hl,kl,el⟩ := store16 h base .X20 6 (by omega) amt.width
    (by have := sub_bound lim 0;omega) (gas+1)
  obtain ⟨t,u,wt,hu,ku,eu⟩ := store16 hl ((wa.reg _ (by decide)).trans base) .X21 8 (by omega)
    ((wa.reg _ (by decide)).trans amt.height) (by have := sub_bound lim 1;omega) gas
  exact ⟨t,u,wa.join wt,hu,kl.trans ku,el.trans eu⟩

end Heap
end GWBasic.Proofs.Text.Expression.Symbols
