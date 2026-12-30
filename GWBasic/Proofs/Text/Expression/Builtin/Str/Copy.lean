import GWBasic.Proofs.Text.Expression.Builtin.Str.Fill
import GWBasic.Proofs.Text.Expression.Binary.Indexed

/-! One pass through copyDigitsText reads one formatted byte, stores it and tests the updated index. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Str

open Spec (Value)
open Spec.MBF
open Interactive.Entry.Packed (Normal)
open Interactive.Entry.Display (Width digits16)

variable {n k j : Nat} {x : Magnitude} {z : Int16}

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq Scratch encoded)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At Kept)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {m u : MachineState} {rs : List XReg}
  {d e : MachineData} {v : Value} {bs : List UInt8} {b : UInt8}

open Temps (ptr start position plus)
open High (HasByte writeByte)
open Interactive.Entry.Reader (chars char_code)


abbrev regs : List XReg := [.X0,.X8,.X19]

structure Copy (s : CPU.State) (d : MachineData) (n : Nat) (b : UInt8) (bs : List UInt8) (j : Nat) : Prop where
  filled : Filled d n b bs j
  src : bytesAt s 65408 bs
  pos : s.get .X19 = .ofNat 64 (65408+j)
  dest : s.get .X16 = ptr n + 2
  idx : s.get .X8 = .ofNat 64 j
  len : s.get .X20 = .ofNat 64 bs.length

theorem store (h : At (n+1) textpc%L.copyDigitsText_4 s m)
    (fill : Filled m.data n b bs j) (lt : j < bs.length)
    (byte : CPU.byte (s.get .X0) = bs[j])
    (pos : s.get .X16 = ptr n + 2) (idx : s.get .X8 = .ofNat 64 j) (gas : Nat) :
    ∃ u, At (n+1) textpc%L.copyDigitsText_8 s u ∧ Filled u.data n b bs (j+1) ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let addr := ptr n + BitVec.ofNat 64 (j+2)
  have := fill.small
  have := fill.short
  have p : addr.toNat = Temps.start n + (j+2) := plus fill.small (by omega)
  have hi : addr.toNat < 139264 := by rw [p,Temps.start];omega
  have mapped := h.area.mapped addr (by rw [p,Temps.start];omega) hi
  have loc : s.get .X16 + s.get .X8 = addr := by
    unfold addr
    rw [pos,idx,BitVec.add_assoc,Nat.add_comm j,BitVec.ofNat_add];rfl
  have act := Temps.storeIndexed (pc := textpc%L.copyDigitsText_4) (h.rep.state.data.pc s.pc)
    .X0 .X16 .X8 loc byte mapped
  obtain ⟨after,k,eq⟩ := h.save (by omega : Temps.start n ≤ addr.toNat) hi act gas
  exact ⟨_,after,fill.put lt,k,eq⟩

theorem copy (h : At (n+1) textpc%L.copyDigitsText s m) (span : Copy s m.data n b bs j)
    (lt : j < bs.length) (gas : Nat) :
    ∃ t u, Frame s t regs ∧ At (n+1)
      (if j+1 < bs.length then textpc%L.copyDigitsText else textpc%L.copyDigitsText_24) t u ∧
      Copy t u.data n b bs (j+1) ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have := span.filled.short
  obtain ⟨a,ha,ka,xa⟩ := Binary.lowLoad (reg:=.X0) h span.pos (by omega) (span.src j lt) (gas+5)
  let q := s.put .X0 (CPU.widen bs[j])
  have fq : Frame s q regs := Frame.refl.put (by decide)
  have byte : CPU.byte (q.get .X0) = bs[j] := by
    rw [get_put,ite_eq_left rfl];exact (by decide +kernel : ∀ b : UInt8, CPU.byte (CPU.widen b) = b) _
  obtain ⟨d,hd,fill,kd,xd⟩ := store ha (span.filled.keep ka) lt byte
    ((fq.reg _ (by decide)).trans span.dest) (by simp [get_put,span.idx]) (gas+4)
  let w := q.put .X19 (q.get .X19 + 1)
  let r := w.put .X8 (w.get .X8 + 1)
  let t := compared r .X8 (r.get .X20 <<< 0)
  have fr : Frame s r regs := (fq.put (by decide)).put (by decide)
  have idx : r.get .X8 = .ofNat 64 (j+1) := by
    simp [q,w,r,get_put,span.idx];simp only [BitVec.ofNat_add]
  have pos : r.get .X19 = .ofNat 64 (65408+(j+1)) := by
    simp [q,w,r,get_put,span.pos,←Nat.add_assoc];simp only [BitVec.ofNat_add]
  have len := (fr.reg .X20 (by decide)).trans span.len
  have flag : t.ge = decide (bs.length ≤ j+1) := by
    rw [Entry.compared_ge,BitVec.shiftLeft_zero,len,idx]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,decide_eq_true_iff,BitVec.le_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  obtain ⟨e,he,ke,xe⟩ := hd.step (textstep%L.copyDigitsText_8 q) (gas+3)
  obtain ⟨f,hf,kf,xf⟩ := he.step (textstep%L.copyDigitsText_12 w) (gas+2)
  obtain ⟨l,hl,kl,xl⟩ := hf.step (textstep%L.copyDigitsText_16 r) (gas+1)
  obtain ⟨u,last,ku,xu⟩ := hl.step (textstep%L.copyDigitsText_20 t) gas
  rw [flag] at last
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_le] at last
  have upper := ke.trans (kf.trans (kl.trans ku))
  exact ⟨t,u,fr.cmp,last,⟨fill.keep upper,span.src.same fr.mem,pos,
    (fr.reg _ (by decide)).trans span.dest,idx,len⟩,((Kept.upper ka).trans kd).trans (.upper upper),
    xa.trans (xd.trans (xe.trans (xf.trans (xl.trans xu))))⟩

end GWBasic.Proofs.Text.Expression.Builtin.Str
