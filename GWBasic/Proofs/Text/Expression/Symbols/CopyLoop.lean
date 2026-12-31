import GWBasic.Proofs.Text.Expression.Symbols.Load
import GWBasic.Proofs.Text.Expression.Symbols.Cell
import GWBasic.Proofs.Text.Expression.Reserve

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment)
open Temps (At Kept ptr plus)
open High (HasByte writeByte)

variable {pc dst next : Int64} {loc : Option Nat} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas n a i j p last : Nat} {r : Fragment} {c : Char} {b : UInt8} {k : Success}
  {x : String}

namespace Copy

/-! The copy loop moves a length-prefixed cell from its final byte back through the length byte. -/

abbrev data (x : String) := x.length.toUInt8 :: Variables.chars x

theorem length (x : String) : (data x).length = x.length+1 := by
  simp [data,Variables.chars,String.length_toList]

structure Filled (d : MachineData) (n : Nat) (x : String) (j : Nat) : Prop where
  small : n < 256
  short : x.length ≤ 255
  chars : ∀ c ∈ x.toList, c.toNat ≤ 255
  bytes : ∀ i (hi : i < (data x).length), j ≤ i → HasByte d (ptr n + .ofNat 64 i) (data x)[i]

theorem Filled.keep (h : Filled d n x j) (k : CPU.PreservesUpper d e) :
    Filled e n x j := by
  have := h.small
  have := h.short
  refine ⟨h.small,h.short,h.chars,?_⟩
  intro i hi le
  have := length x
  have a := plus h.small (j:=i) (by omega)
  unfold Temps.start at a
  exact (k.memory _ _ (by omega) (by omega)).trans (h.bytes i hi le)

theorem Filled.put (h : Filled d n x (j+1)) (hi : j < (data x).length) :
    Filled (writeByte d (ptr n + .ofNat 64 j) (data x)[j]) n x j := by
  have := h.small
  have := h.short
  have := length x
  have a := plus h.small (j:=j) (by omega)
  refine ⟨h.small,h.short,h.chars,?_⟩
  intro i lt le
  by_cases eq : i = j
  · subst i;exact High.getByte ..
  have b := plus h.small (j:=i) (by omega)
  unfold Temps.start at a b
  unfold HasByte
  rw [High.apart _ _ _ (by omega) (by omega)]
  exact h.bytes _ lt (by omega)

theorem Filled.result (h : Filled d n x 0) : StringAt d (.ofNat 64 n) x := by
  have := h.small
  refine ⟨by rw [BitVec.toNat_ofNat];omega,by have := h.short;omega,h.chars,?_,?_⟩
  · have first := h.bytes 0 (by rw [length];omega) (Nat.zero_le _)
    rw [show ptr n + BitVec.ofNat 64 0 = ptr n by simp] at first
    exact first
  · intro j lt
    exact h.bytes (j+1) (by rw [data,List.length_cons];omega) (Nat.zero_le _)

structure Span (s : CPU.State) (d : MachineData) (n i : Nat) (x : String) (j : Nat) : Prop where
  filled : Filled d n x (j+1)
  fit : i+256 ≤ 65536
  live : j < (data x).length
  bytes : bytesAt s i (data x)
  src : s.get .X19 = .ofNat 64 i
  dst : s.get .X16 = ptr n
  idx : s.get .X20 = .ofNat 64 j

/-! Each iteration loads one low-memory byte and writes exactly one byte of the new temporary. -/

theorem store (h : At (n+1) textpc%L.copyVariable_4 s m)
    (fill : Filled m.data n x (j+1)) (lt : j < (data x).length)
    (byte : CPU.byte (s.get .X0) = (data x)[j])
    (pos : s.get .X16 = ptr n) (idx : s.get .X20 = .ofNat 64 j) (gas : Nat) :
    ∃ u, At (n+1) textpc%L.copyVariable_8 s u ∧ Filled u.data n x j ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let addr := ptr n + BitVec.ofNat 64 j
  have := fill.small
  have := fill.short
  have := length x
  have p : addr.toNat = Temps.start n + j := plus fill.small (by omega)
  have hi : addr.toNat < 139264 := by rw [p,Temps.start];omega
  have mapped := h.area.mapped addr (by rw [p,Temps.start];omega) hi
  have loc : s.get .X16 + s.get .X20 = addr := by rw [pos,idx]
  have act := Temps.storeIndexed (pc := textpc%L.copyVariable_4) (h.rep.state.data.pc s.pc)
    .X0 .X16 .X20 loc byte mapped
  obtain ⟨after,k,eq⟩ := h.save (by omega : Temps.start n ≤ addr.toNat) hi act gas
  exact ⟨_,after,fill.put lt,k,eq⟩

abbrev regs : List XReg := [.X0,.X20]

theorem copy (h : At (n+1) textpc%L.copyVariable s m) (span : Span s m.data n i x j)
    (gas : Nat) :
    ∃ t u, Frame s t regs ∧ At (n+1) textpc%L.copyVariable_8 t u ∧
      Filled u.data n x j ∧ t.get .X20 = .ofNat 64 j ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have := span.filled.short
  have := span.live
  have := length x
  have := span.fit
  have addr : s.get .X19 + s.get .X20 = .ofNat 64 (i+j) := by rw [span.src,span.idx,BitVec.ofNat_add]
  obtain ⟨a,ha,ka,xa⟩ := lowLoad (reg:=.X0) h addr (by omega) (span.bytes j span.live) (gas+1)
  let q := s.put .X0 (CPU.widen (data x)[j])
  have fq : Frame s q [.X0] := Frame.refl.put (by decide)
  have byte : CPU.byte (q.get .X0) = (data x)[j] := by
    rw [get_put,ite_eq_left rfl];exact (by decide +kernel : ∀ b : UInt8, CPU.byte (CPU.widen b) = b) _
  have idx : q.get .X20 = .ofNat 64 j := (fq.reg _ (by decide)).trans span.idx
  obtain ⟨d,hd,fill,kd,xd⟩ := store ha (span.filled.keep ka) span.live byte
    ((fq.reg _ (by decide)).trans span.dst) idx gas
  exact ⟨q,d,fq.weaken (by decide),hd,fill,idx,(Kept.upper ka).trans kd,xa.trans xd⟩

/-! The final iteration copies the length field, including for the empty string. -/

verify_text L.copyVariable_8 .. L.copyVariable_16

theorem loop (h : At (n+1) textpc%L.copyVariable s m) (span : Span s m.data n i x j)
    (gas : Nat) :
    ∃ t u, Frame s t regs ∧ At (n+1) textpc%L.atomReady t u ∧
      StringAt u.data (.ofNat 64 n) x ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+5*j+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  induction j generalizing s m with
  | zero =>
    obtain ⟨t,a,fr,ha,fill,idx,ka,ea⟩ := copy h span (gas+1)
    obtain ⟨u,last,ku,eu⟩ := ha.step (textstep%L.copyVariable_8 _) gas
    rw [ite_eq_left (by rw [idx];decide)] at last
    exact ⟨t,u,fr,last,(fill.keep ku).result,ka.trans (.upper ku),ea.trans eu⟩
  | succ j ih =>
    let g := gas+5*j+3
    obtain ⟨q,a,fq,ha,fill,idx,ka,ea⟩ := copy h span (g+3)
    obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.copyVariable_8 _) (g+2)
    have := span.filled.short
    have := length x
    have := span.live
    have pos : q.get .X20 ≠ 0 := by
      rw [idx,ne_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat];change ¬ (j+1)%2^64 = 0;omega
    rw [ite_eq_right (by simp only [beq_iff_eq];exact pos)] at hb
    let r := q.put .X20 (q.get .X20 - 1)
    obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.copyVariable_12 _) (g+1)
    obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.copyVariable_16 r) g
    have fr : Frame s r regs := fq.put (by decide)
    have k := kb.trans (kd.trans ke)
    have dec : r.get .X20 = .ofNat 64 j := by
      rw [get_put,ite_eq_left rfl,idx,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have next : Span r e.data n i x j :=
      ⟨fill.keep k,span.fit,by omega,span.bytes.same fr.mem,(fr.reg _ (by decide)).trans span.src,
        (fr.reg _ (by decide)).trans span.dst,dec⟩
    obtain ⟨t,u,ft,last,slot,ku,eu⟩ := ih he next
    refine ⟨t,u,fr.trans ft,last,slot,(ka.trans (.upper k)).trans ku,?_⟩
    rw [show gas+5*(j+1)+3 = g+3+2 by unfold g;omega,ea,eb,ed,ee]
    exact eu

end Copy
end GWBasic.Proofs.Text.Expression.Symbols
