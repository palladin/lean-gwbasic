import GWBasic.Proofs.Text.Expression.Symbols.Copy

/-! The final iteration copies the length field, including for the empty string. -/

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
