import GWBasic.Proofs.Text.Expression.Symbols.Heap.Search

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put compared compared_eq)
open Interactive.Entry.Flow (size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment)
open Spec (Code Datum Symbol)
open Calls (Space Slot)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst target : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {e : MachineData}
  {gas n a i j p last : Nat} {r : Fragment} {xs : Code} {b : UInt8} {st : Stack} {v : Datum}
  {rs : List XReg} {sym : Symbol} {ix : List Nat} {ret : Int64} {dim : Bool}

namespace Heap

open Spec (Binding)

variable {row : Binding} {older : List Binding} {x y : Word} {ptr off : Nat}
  {ctx : Context st dst ret} {dims : List Nat} {ans : Option Nat}

/-! Express the scalar, vector and matrix cases in the same column-major address calculation. -/

abbrev sub (ix : List Nat) (i : Nat) := ix[i]?.getD 0
abbrev extent (dims : List Nat) (i : Nat) := dims[i]?.getD 1
abbrev linear (ix dims : List Nat) := sub ix 0 + sub ix 1 * extent dims 0

def offset (ix dims : List Nat) : Option Nat :=
  if ix.length ≠ dims.length then none
  else if sub ix 0 < extent dims 0 ∧ sub ix 1 < extent dims 1 then some (linear ix dims) else none

theorem shortList {ls : List Nat} (h : ls.length ≤ 2) :
    ls = [] ∨ (∃ i, ls = [i]) ∨ (∃ i j, ls = [i,j]) := by
  match ls with
  | [] => exact .inl rfl
  | [i] => exact .inr (.inl ⟨i,rfl⟩)
  | [i,j] => exact .inr (.inr ⟨i,j,rfl⟩)
  | _::_::_::_ => simp at h

theorem product (h : dims.length ≤ 2) : dims.prod = extent dims 0 * extent dims 1 := by
  rcases shortList h with rfl|⟨i,rfl⟩|⟨i,j,rfl⟩ <;> simp [extent]

theorem within (rec : Record s row older)
    (ok : sub ix 0 < extent row.dimensions 0 ∧ sub ix 1 < extent row.dimensions 1) :
    linear ix row.dimensions < row.cells.size := by
  rw [rec.fields.2.2.2.2.2.1,product rec.fields.2.2.2.1]
  have lt := Nat.mul_le_mul_right (extent row.dimensions 0) ok.2
  rw [Nat.succ_mul,Nat.mul_comm (extent row.dimensions 1)] at lt
  unfold linear
  omega

theorem sub_bound (h : Indices ix) (i : Nat) : sub ix i ≤ 32767 := by
  unfold sub
  cases e : ix[i]? with
  | none => exact Nat.zero_le _
  | some a => exact h.2 _ (List.mem_of_getElem? e)

theorem extent_bound (rec : Record s row older) (i : Nat) : extent row.dimensions i ≤ 32768 := by
  unfold extent
  cases e : row.dimensions[i]? with
  | none => exact show 1 ≤ 32768 by decide
  | some a => exact (rec.fields.2.2.2.2.1 _ (List.mem_of_getElem? e)).2

/-! Relate the specification’s stride loop to the two subscript fields checked by the assembly. -/

abbrev bad := Spec.Error.message "Subscript out of range"

def fromOffset (ans : Option Nat) : Spec.Action Nat := match ans with
  | none => throw bad
  | some i => pure i

theorem singleIndex (name : Symbol) (cells : Array Datum) (i a : Nat) :
    Binding.offset ⟨name,[a],cells⟩ [i] = fromOffset (offset [i] [a]) := by
  by_cases lt : i < a
  · have ne := Nat.not_le.mpr lt
    simp [offset,linear,sub,extent,fromOffset,Binding.offset,lt,ne,List.forIn_cons,Std.toStream,Std.Stream.next?]
  have ge := Nat.le_of_not_gt lt
  simp [offset,sub,extent,fromOffset,Binding.offset,lt,ge,List.forIn_cons,Std.toStream,Std.Stream.next?]

theorem matrixIndex (name : Symbol) (cells : Array Datum) (i j a b : Nat) :
    Binding.offset ⟨name,[a,b],cells⟩ [i,j] = fromOffset (offset [i,j] [a,b]) := by
  by_cases x : i < a <;> by_cases y : j < b
  all_goals
    simp [offset,linear,sub,extent,fromOffset,Binding.offset,x,y,List.forIn_cons,Std.toStream,Std.Stream.next?,
      show i ≥ a ↔ ¬i < a from Nat.not_lt.symm, show j ≥ b ↔ ¬j < b from Nat.not_lt.symm]

theorem specOffset (rank : row.dimensions.length ≤ 2) (bounds : Indices ix) :
    row.offset ix = fromOffset (offset ix row.dimensions) := by
  by_cases same : ix.length = row.dimensions.length
  case neg =>
    rw [Binding.offset,offset,ite_eq_left same,ite_eq_left (bne_iff_ne.mpr same)]
    rfl
  obtain ⟨name,dims,cells⟩ := row
  change dims.length ≤ 2 at rank
  change ix.length = dims.length at same
  rcases shortList rank with rfl|⟨a,rfl⟩|⟨a,b,rfl⟩ <;>
    rcases shortList bounds.1 with rfl|⟨i,rfl⟩|⟨i,j,rfl⟩
  all_goals try simp at same
  · rfl
  · exact singleIndex ..
  · exact matrixIndex ..

/-! Read the physical rank after a name match. Only a scalar bypasses the dimension checks. -/

verify_text L.compareLetter_28 .. L.compareLetter_28
verify_text L.compareLetter_36 .. L.compareLetter_48

abbrev bodyPC : Int64 := textpc%L.compareLetter_52
abbrev resolved : Int64 := textpc%L.nameResolved
abbrev invalid : Int64 := textpc%L.badSubscript

def rankSite (ix dims : List Nat) : Int64 :=
  if ix.length ≠ dims.length then invalid else if ix.length = 0 then resolved else bodyPC

theorem rankPath (rank : s.get .X0 = .ofNat 64 dims.length) (count : s.get .X7 = .ofNat 64 ix.length)
    (bounds : Indices ix) (len : dims.length ≤ 2) :
    ∃ t, Frame s t [.X19] ∧ (ix.length = dims.length → t.get .X19 = s.get .X19 + 56) ∧
      Path 4 textpc%L.compareLetter_36 s (rankSite ix dims) t := by
  have p := steps% L.compareLetter_36 .. L.compareLetter_40 from s
  have cmp : (compared s .X0 (s.get .X7 <<< (0:Nat))).equal = decide (ix.length = dims.length) := by
    rw [compared_eq,rank,count,BitVec.shiftLeft_zero]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,widthEq _ _ (by omega) (by have := bounds.1;omega),eq_comm]
  rw [cmp] at p
  by_cases same : ix.length = dims.length
  case neg =>
    rw [ite_eq_left (by simp [same])] at p
    rw [rankSite,ite_eq_left same]
    exact ⟨_,Frame.refl.cmp,fun h => False.elim (same h),p.extend (by decide)⟩
  rw [ite_eq_right (by simp [same])] at p
  have q := extendStep (extendStep p (textstep%L.compareLetter_44 _)) (textstep%L.compareLetter_48 _)
  let t := (compared s .X0 (s.get .X7 <<< (0:Nat))).put .X19 (s.get .X19 + 56)
  have f : Frame s t [.X19] := Frame.refl.cmp.put (by decide)
  refine ⟨t,f,by simp [t,get_put],?_⟩
  have zero : (t.get .X7 == 0) = decide (ix.length = 0) := by
    rw [f.reg _ (by decide),count]
    exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,decide_eq_true_eq]; exact widthEq _ 0 (by omega) (by decide))
  change Path 4 _ s (if (t.get .X7 == 0) then resolved else bodyPC) t at q
  rw [zero] at q
  simpa only [rankSite,ite_eq_right (show ¬ix.length ≠ dims.length from fun h => h same),decide_eq_true_eq] using q

theorem rank (h : Top w env shadow r loc lines last target st n xs hit s m)
    (q : Query ptr false sym ix s) (rec : Record s row older)
    (bounds : Indices ix) (addr : s.get .X27 = .ofNat 64 (start row older))
    (base : s.get .X19 = .ofNat 64 (start row older)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X0,.X19] ∧
      Top w env shadow r loc lines last target st n xs (rankSite ix row.dimensions) t u ∧
      (ix.length = row.dimensions.length → t.get .X19 = .ofNat 64 (start row older+56)) ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have lt := (region rec.fits).2
  obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.compareLetter_28 _) (gas+5)
  rw [q.mode,ite_eq_right (by decide)] at ha
  obtain ⟨b,hb,kb,eb⟩ := load8 ha addr .X0 3 (by omega) rec.rank (gas+4)
  have f : Frame s (s.put .X0 (CPU.widen row.dimensions.length.toUInt8)) [.X0] := Frame.refl.put (by decide)
  have len := rec.fields.2.2.2.1
  obtain ⟨t,ft,pos,path⟩ := rankPath (dims:=row.dimensions)
    (by rw [get_put,ite_eq_left rfl,fieldByte _ (by omega)]) (q.keep f).rank bounds len
  obtain ⟨g,u,le,hu,ku,eu⟩ := hb.walk path gas
  have fr : Frame s t [.X0,.X19] := (f.weaken (by decide)).trans (ft.weaken (by decide))
  refine ⟨g,t,u,le,fr,h.move fr hu (ka.trans (kb.trans ku)),?_,ea.trans (eb.trans eu)⟩
  intro same
  rw [pos same,f.reg _ (by decide),base,BitVec.ofNat_add]
  rfl

/-! Read the two extents and restore both indices, using stride one and index zero for a missing axis. -/

structure Axes (ix dims : List Nat) (s : CPU.State) : Prop where
  first : s.get .X16 = .ofNat 64 (sub ix 0)
  second : s.get .X17 = .ofNat 64 (sub ix 1)
  width : s.get .X20 = .ofNat 64 (extent dims 0)
  height : s.get .X21 = .ofNat 64 (extent dims 1)

theorem dimensions (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix)
    n xs bodyPC s m) (rec : Record s row older)
    (addr : s.get .X27 = .ofNat 64 (start row older)) (gas : Nat) :
    ∃ t u, Frame s t [.X16,.X17,.X20,.X21] ∧
      Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix)
        n xs textpc%L.compareLetter_64 t u ∧ Axes ix row.dimensions t ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨lo,hi⟩ := region rec.fits
  have buf : bytesAt s (start row older+6)
      (littleEndian (extent row.dimensions 0) 2 ++ littleEndian (extent row.dimensions 1) 2) := by
    apply memory (p:=start row older + 6) rec.fields.2.2.2.2.2.2.2.1 (by omega)
    simp only [littleEndian,List.length_append,List.length_map,List.length_range]
    omega
  obtain ⟨w1,w2⟩ := bytesAt.append.mp buf
  change bytesAt s (start row older + 8) _ at w2
  obtain ⟨l,hl,kl,el⟩ := load16 h.machine addr .X20 6 (by omega)
    (by have := extent_bound rec 0;omega) w1 (gas+2)
  obtain ⟨v,hv,kv,ev⟩ := load16 hl (p:=start row older) (by simp [get_put,addr]) .X21 8 (by omega)
    (by have := extent_bound rec 1;omega) (w2.same rfl) (gas+1)
  have sp : Space m.data ctx.p := Space.live h
  have lo' := sp.lower
  have hi' := ctx.upper
  have off := ctx.offset
  have pair := kl.trans kv
  obtain ⟨first,z⟩ := Calls.retrieve h
  obtain ⟨second,_⟩ := Calls.retrieve z
  have first' : Slot m.data (ctx.p+64) (.ofNat 64 (sub ix 0)) := first
  have second' : Slot m.data (ctx.p+72) (.ofNat 64 (sub ix 1)) := second
  obtain ⟨u,last',ku,eu⟩ := Calls.two hv (sp.keep pair) .X16 .X17 64
    (first'.keep (by omega) pair) (second'.keep (by omega) pair) gas
  refine ⟨_,u,?_,h.move (rs:=[.X16,.X17,.X20,.X21]) (by keep_registers) last' (pair.trans ku),?_,
    el.trans (ev.trans eu)⟩
  · keep_registers
  constructor <;> simp [get_put]

end Heap
end GWBasic.Proofs.Text.Expression.Symbols
