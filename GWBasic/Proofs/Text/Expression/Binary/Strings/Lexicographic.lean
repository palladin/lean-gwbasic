import GWBasic.Proofs.Text.Expression.Binary.Strings.Suffix

namespace GWBasic.Proofs.Text.Expression.Binary.Strings

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Temps (At)
open Spec (Datum)

variable {s t : CPU.State} {m u : MachineState} {d : MachineData} {a n i j gas : Nat} {p q : Word}
  {b : UInt8} {x y : String} {w : Spec.Workspace} {last : Nat} {r : Statement.Fragment}
  {k : Action.Done Datum} {cs ds : List Char} {c f : Char}

/-! The loop stops when either suffix is empty. A shorter first string branches to lesserValue. -/

verify_text L.compareBytes .. L.compareBytes_16
verify_text L.compareLength .. L.compareLength_4

def decision : Ordering → Int64
  | .lt => textpc%L.lesserValue
  | .eq => textpc%L.compareLength_8
  | .gt => textpc%L.greaterValue

def check : List Char → List Char → Int64
  | [], [] => decision .eq
  | [], _ :: _ => decision .lt
  | _ :: _, [] => decision .gt
  | _ :: _, _ :: _ => textpc%L.compareBytes_16

theorem lengthsPath (scan : Scan s d p q i cs ds) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.compareBytes s (check cs ds) t := by
  let a := compared s .X8 (s.get .X21)
  have le := scan.left.short
  have bound := scan.right.short
  have left : a.equal = true ↔ cs.length = 0 := by
    simp only [a,compared_eq,scan.index,scan.len,beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat]
    omega
  have start := Path.step (textstep%L.compareBytes s)
  simp only [BitVec.shiftLeft_zero] at start
  have fst := start.add (Path.step (textstep%L.compareBytes_4 a))
  simp only [left] at fst
  cases cs with
  | nil =>
    rw [ite_eq_left (by simp)] at fst
    let c := compared a .X21 (a.get .X22)
    have cmp := Path.step (textstep%L.compareLength a)
    simp only [BitVec.shiftLeft_zero] at cmp
    have path := (fst.add cmp).add (Path.step (textstep%L.compareLength_4 c))
    have less : (!c.ge) = true ↔ ds.length ≠ 0 := by
      simp only [c,a,compared_ge,get_compared,Bool.not_eq_true',decide_eq_false_iff_not,
        scan.len,scan.size,BitVec.le_def,BitVec.toNat_ofNat,List.length_nil]
      omega
    simp only [less] at path
    cases ds with
    | nil =>
      rw [ite_eq_right (by simp)] at path
      exact ⟨c,Frame.refl.cmp.cmp,path⟩
    | cons =>
      rw [ite_eq_left (by simp)] at path
      exact ⟨c,Frame.refl.cmp.cmp,path⟩
  | cons =>
    rw [ite_eq_right (by simp)] at fst
    let c := compared a .X8 (a.get .X22)
    have cmp := Path.step (textstep%L.compareBytes_8 a)
    simp only [BitVec.shiftLeft_zero] at cmp
    have path := (fst.add cmp).add (Path.step (textstep%L.compareBytes_12 c))
    have right : c.equal = true ↔ ds.length = 0 := by
      simp only [c,a,compared_eq,get_compared,scan.index,scan.size,beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat]
      omega
    simp only [right] at path
    cases ds with
    | nil =>
      rw [ite_eq_left (by simp)] at path
      exact ⟨c,Frame.refl.cmp.cmp,path⟩
    | cons =>
      rw [ite_eq_right (by simp)] at path
      exact ⟨c,Frame.refl.cmp.cmp,path⟩

/-! Read two characters when neither suffix is empty, keeping the next pair of suffixes ready. -/

abbrev fetched : List XReg := [.X8,.X0,.X16]

theorem fetch (h : At n textpc%L.compareBytes_16 s m)
    (scan : Scan s m.data p q i (c::cs) (f::ds)) (gas : Nat) :
    ∃ t u, Frame s t fetched ∧ At n textpc%L.compareBytes_28 t u ∧
      Scan t u.data p q (i+1) cs ds ∧ t.get .X0 = .ofNat 64 c.toNat ∧
      t.get .X16 = .ofNat 64 f.toNat ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,kb,first⟩ := h.step (textstep%L.compareBytes_16 s) (gas+2)
  let a := s.put .X8 (s.get .X8 + 1)
  have idx : a.get .X8 = BitVec.ofNat 64 (i+1) := by simp [a,get_put,scan.index,BitVec.ofNat_add]
  have addr : a.get .X19 + a.get .X8 = cell p (i+1) := by rw [idx];simp [a,get_put,cell,scan.first]
  obtain ⟨v,hv,kv,second⟩ := indexedLoad (r := .X0) hb addr (scan.left.keep kb).head (gas+1)
  let j := a.put .X0 (CPU.widen c.toNat.toUInt8)
  have src : j.get .X20 + j.get .X8 = cell q (i+1) := by
    have pos : a.get .X20 = address q := by simp [a,get_put,scan.second]
    simp [j,get_put,idx,pos,cell]
  obtain ⟨u,last,ku,third⟩ := indexedLoad (r := .X16) hv src (scan.right.keep (kb.trans kv)).head gas
  let t := j.put .X16 (CPU.widen f.toNat.toUInt8)
  have fr : Frame s t fetched := by unfold t j a;keep_registers
  have kept := kb.trans (kv.trans ku)
  refine ⟨t,u,fr,last,⟨scan.left.tail.keep kept,scan.right.tail.keep kept,?_,
    (fr.reg _ (by decide)).trans scan.first,(fr.reg _ (by decide)).trans scan.second,?_,?_⟩,
    ?_,?_,kept,(first.trans second).trans third⟩
  · simp [t,j,get_put,idx]
  · rw [fr.reg _ (by decide),scan.len,List.length_cons,show i+(cs.length+1) = i+1+cs.length by omega]
  · rw [fr.reg _ (by decide),scan.size,List.length_cons,show i+(ds.length+1) = i+1+ds.length by omega]
  · have le := scan.left.bytes c List.mem_cons_self
    simp [t,j,get_put,fromByte (by omega : c.toNat < 256)]
  · have le := scan.right.bytes f List.mem_cons_self
    simp [t,get_put,fromByte (by omega : f.toNat < 256)]

/-! Compare unsigned bytes. For equal characters Kraken continues at the length tests. -/

verify_text L.compareBytes_28 .. L.compareBytes_40

def nextPC : Ordering → Int64
  | .lt => decision .lt
  | .eq => textpc%L.compareBytes
  | .gt => decision .gt

theorem byteOrder (left : s.get .X0 = .ofNat 64 c.toNat) (right : s.get .X16 = .ofNat 64 f.toNat)
    (lc : c.toNat ≤ 255) (lf : f.toNat ≤ 255) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.compareBytes_28 s (nextPC (compare c f)) t := by
  let t := compared s .X0 (s.get .X16)
  have first := Path.step (textstep%L.compareBytes_28 s)
  simp only [BitVec.shiftLeft_zero] at first
  have two := first.add (Path.step (textstep%L.compareBytes_32 t))
  have less : (!t.ge) = true ↔ c.toNat < f.toNat := by
    simp only [t,compared_ge,Bool.not_eq_true',decide_eq_false_iff_not,
      left,right,BitVec.le_def,BitVec.toNat_ofNat]
    omega
  rw [cmp]
  refine ⟨t,Frame.refl.cmp,?_⟩
  split
  · rename_i lt
    rw [ite_eq_left (less.mpr lt)] at two
    exact two.extend (by decide)
  rename_i ge
  rw [ite_eq_right (mt less.mp ge)] at two
  have three := two.add (Path.step (textstep%L.compareBytes_36 t))
  have ne : (!t.equal) = true ↔ c.toNat ≠ f.toNat := by
    simp only [t,compared_eq,Bool.not_eq_true',beq_eq_false_iff_ne,
      left,right,ne_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat]
    omega
  split
  · rename_i eq
    rw [ite_eq_right (mt ne.mp (fun no => no eq))] at three
    exact three.add (Path.step (textstep%L.compareBytes_40 t))
  · rename_i diff
    rw [ite_eq_left (ne.mpr diff)] at three
    exact three.extend (by decide)

theorem onePair (h : At n textpc%L.compareBytes_16 s m)
    (scan : Scan s m.data p q i (c::cs) (f::ds)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t fetched ∧ At n (nextPC (compare c f)) t u ∧
      Scan t u.data p q (i+1) cs ds ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨j,b,fj,hb,k,l,r,kb,x⟩ := fetch h scan (gas+4)
  obtain ⟨t,ft,path⟩ := byteOrder l r (scan.left.bytes c List.mem_cons_self)
    (scan.right.bytes f List.mem_cons_self)
  obtain ⟨g,u,le,last,ku,y⟩ := hb.walk path gas
  exact ⟨g,t,u,le,fj.trans (ft.weaken (by decide)),last,k.keep ft ku,kb.trans ku,x.trans y⟩

/-! Complete the string comparison for every possible pair of suffixes, including empty strings. -/

theorem compareBytes (h : At n textpc%L.compareBytes s m) (scan : Scan s m.data p q i cs ds)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t fetched ∧ At n (decision (compare cs ds)) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+11*cs.length+4) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction cs generalizing s m i ds gas with
  | nil =>
    obtain ⟨t,fr,path⟩ := lengthsPath scan
    obtain ⟨g,u,le,last,kept,eq⟩ := h.walk path gas
    have target : check [] ds = decision (compare [] ds) := by cases ds <;> rfl
    rw [target] at last
    exact ⟨g,t,u,le,fr.weaken (by decide),last,kept,eq⟩
  | cons c cs ih =>
    rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc]
    obtain ⟨q,fq,path⟩ := lengthsPath scan
    obtain ⟨j,b,lo,hb,kb,x⟩ := h.walk path (gas+11*cs.length+11)
    cases ds with
    | nil => exact ⟨j,q,b,by omega,fq.weaken (by decide),hb,kb,x⟩
    | cons f ds =>
      obtain ⟨l,rfl⟩ := splitGas j 7
      obtain ⟨k,t,u,le,ft,last,after,ku,y⟩ := onePair hb (scan.keep fq kb) l
      have fr := (fq.weaken (by decide)).trans ft
      have kept := kb.trans ku
      rw [List.compare_cons_cons]
      cases ord : compare c f with
      | lt =>
        rw [ord] at last
        exact ⟨k,t,u,by omega,fr,last,kept,x.trans y⟩
      | gt =>
        rw [ord] at last
        exact ⟨k,t,u,by omega,fr,last,kept,x.trans y⟩
      | eq =>
        rw [ord] at last
        obtain ⟨a,rfl⟩ := splitGas k (11*cs.length+4)
        obtain ⟨g,v,w,low,fv,endAt,kw,z⟩ := ih last after a
        rw [←Nat.add_assoc] at y
        exact ⟨g,v,w,by omega,fr.trans fv,endAt,kept.trans kw,(x.trans y).trans z⟩

end GWBasic.Proofs.Text.Expression.Binary.Strings
