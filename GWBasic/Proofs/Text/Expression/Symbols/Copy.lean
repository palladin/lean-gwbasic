import GWBasic.Proofs.Text.Expression.Symbols.TextCell

/-! Each iteration loads one low-memory byte and writes exactly one byte of the new temporary. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Temps (ptr plus position)
open High (HasByte writeByte)
variable {x : String}


namespace Copy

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

end Copy

end GWBasic.Proofs.Text.Expression.Symbols
