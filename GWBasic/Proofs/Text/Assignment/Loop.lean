import GWBasic.Proofs.Text.Assignment.Copy

/-! The machine copies from the last character down to the length. The resulting memory is the same as a forward write. -/

namespace GWBasic.Proofs.Text.Assignment

open Core AArch64 Interactive Expression Expression.Symbols
open Spec (Datum Symbol Binding NumericType Value)
open Variables (Unique occupied entries entry contains chars view)
open Symbols.Heap (position start used region lengths)

variable {s t : CPU.State} {env : Runtime} {w shadow : Spec.Workspace}
  {row : Binding} {older newer rows : List Binding} {j pos lo hi : Nat}
  {sym : Symbol} {ix : List Nat} {v : Datum} {value : Value} {ty : NumericType}
  {letter : Fin 26} {bs : List UInt8}

open Entry (Writes)
open Entry.Flow.Assignment (name regs)
open Kraken.AArch64 (MachineData MachineState)

variable {m u : MachineState} {d e : MachineData} {n i : Nat} {x : String}

open Entry (Frame get_put byte_widen)
open Expression.Temps (At)
variable {word : Word}


verify_text L.copyText_8 .. L.copyText_16

theorem loop (h : At n textpc%L.copyText s m) (slot : StringAt m.data word x)
    (lt : j < (data x).length) (fit : pos+256 ≤ 65536)
    (src : s.get .X17 = Expression.address word) (dst : s.get .X19 = .ofNat 64 pos)
    (idx : s.get .X20 = .ofNat 64 j) (gas : Nat) :
    ∃ t u, Writes s t pos ((data x).take (j+1)) regs ∧ At n textpc%L.afterStatement t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+5*j+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  induction j generalizing s m with
  | zero =>
    obtain ⟨t,a,wr,ha,_,_,index,ka,ea⟩ := copy h slot lt fit src dst idx (gas+1)
    obtain ⟨u,last,ku,eu⟩ := ha.step (textstep%L.copyText_8 _) gas
    rw [ite_eq_left (by rw [index];decide)] at last
    exact ⟨t,u,wr,last,ka.trans ku,ea.trans eu⟩
  | succ j ih =>
    let g := gas+5*j+3
    obtain ⟨q,a,wr,ha,source,dest,index,ka,ea⟩ := copy h slot lt fit src dst idx (g+3)
    obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.copyText_8 _) (g+2)
    have := slot.short
    have := dataSize x
    have nz : q.get .X20 ≠ 0 := by
      rw [index,ne_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat];change ¬ (j+1)%2^64 = 0;omega
    rw [ite_eq_right (by simp only [beq_iff_eq];exact nz)] at hb
    let r := q.put .X20 (q.get .X20 - 1)
    obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.copyText_12 _) (g+1)
    obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.copyText_16 r) g
    have fr : Frame q r [.X20] := Frame.refl.put (by decide)
    have k := ka.trans (kb.trans (kd.trans ke))
    have dec : r.get .X20 = .ofNat 64 j := by
      rw [get_put,ite_eq_left rfl,index,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨t,u,init,last,ku,eu⟩ := ih he (slot.keep k) (by omega)
      ((fr.reg _ (by decide)).trans source) ((fr.reg _ (by decide)).trans dest) dec
    refine ⟨t,u,?_,last,k.trans ku,?_⟩
    · rw [List.take_succ_eq_append_getElem lt]
      refine Writes.snoc ?_ init ?_
      · rw [List.length_take,Nat.min_eq_left (by omega)]
        exact wr.after (fr.weaken (by decide))
      · rw [List.length_take];omega
    · rw [show gas+5*(j+1)+3 = g+3+2 by unfold g;omega,ea,eb,ed,ee]
      exact eu

end GWBasic.Proofs.Text.Assignment
