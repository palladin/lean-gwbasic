import GWBasic.Proofs.Text.Expression.Symbols.Heap.Patch

/-! The letter loop writes only the name. The zero loop fills the complete payload and returns its address. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put)
open Interactive.Entry.Flow (size)
open Kraken.AArch64 (MachineState)
open Spec (Datum Symbol)
open Temps (At)

variable {s t : CPU.State} {m u : MachineState} {gas n a i j p : Nat} {b : UInt8} {v : Datum}
  {sym : Symbol} {ix : List Nat} {bs : List UInt8}

namespace Heap

open Variables (chars)
open Interactive.Entry (Writes)

variable {ptr : Nat}

verify_text L.haveTop_48 .. L.haveTop_52

theorem writeName (h : At n textpc%L.haveTop_48 s m)
    (src : s.get .X5 = .ofNat 64 ptr) (dest : s.get .X27 = .ofNat 64 p)
    (len : s.get .X8 = .ofNat 64 sym.name.length)
    (small : 0 < sym.name.length ∧ sym.name.length ≤ 40)
    (lhs : ptr+sym.name.length ≤ 63600) (rhs : p+56 ≤ 61324)
    (away : ptr+sym.name.length ≤ p ∨ p+56 ≤ ptr)
    (buf : bytesAt s ptr (chars sym.name)) (gas : Nat) :
    ∃ t u, Writes s t (p+10) (chars sym.name) [.X0,.X3,.X14] ∧ At n copied t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+5*sym.name.length+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨z,hz,kz,ez⟩ := h.step (textstep%L.haveTop_48 _) (gas+5*sym.name.length+1)
  obtain ⟨v,hv,kv,ev⟩ := hz.step (textstep%L.haveTop_52 _) (gas+5*sym.name.length)
  let a := (s.put .X14 (s.get .X27 + 10)).put .X3 0
  have f : Frame s a [.X0,.X3,.X14] := by keep_registers
  obtain ⟨t,u,wt,hu,ku,eu⟩ := copy (i:=0) (p:=p+10) (ptr:=ptr) (bs:=chars sym.name) hv
    ((f.reg _ (by decide)).trans src) (by simp [get_put,dest,BitVec.ofNat_add]) (by simp [get_put])
    (by rw [lengths,Nat.zero_add];exact (f.reg _ (by decide)).trans len)
    (by rw [lengths];omega) (by rw [lengths];omega)
    (by rw [lengths];omega) (by rw [lengths];omega) (by rw [lengths];omega) (buf.same f.mem) gas
  rw [lengths] at eu
  exact ⟨t,u,(wt.weaken (by decide)).before f,hu,kz.trans (kv.trans ku),ez.trans (ev.trans eu)⟩

theorem zeroAll (h : At n copied s m)
    (base : s.get .X27 = .ofNat 64 p) (pos : s.get .X19 = .ofNat 64 p)
    (bytes : s.get .X16 = .ofNat 64 (fresh sym ix).size) (lim : Indices ix)
    (fit : p+(fresh sym ix).size ≤ 61324) (gas : Nat) :
    ∃ t u, Writes s t (p+56) (List.replicate (payloadSize sym ix) 0) [.X16,.X19] ∧
      At n resolved t u ∧ CPU.PreservesUpper m.data u.data ∧ t.get .X19 = .ofNat 64 (p+56) ∧
      Console.cycle .terminal (gas+4*payloadSize sym ix+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have lt := (amount sym lim).1
  obtain ⟨b,hb,kb,eb⟩ := h.step (textstep%L.saveLetter_20 _) (gas+4*payloadSize sym ix)
  have f : Frame s (s.put .X19 (s.get .X19 + 56)) [.X16,.X19] := Frame.refl.put (by decide)
  obtain ⟨t,u,wt,hu,ku,eu⟩ := zeros (j:=payloadSize sym ix) hb ((f.reg _ (by decide)).trans base)
    (by simp [total sym lim,get_put,bytes]) (by unfold payloadSize;omega) (by unfold payloadSize;omega) gas
  exact ⟨t,u,(wt.weaken (by decide)).before f,hu,kb.trans ku,
    by rw [wt.reg _ (by decide),get_put,ite_eq_left rfl,pos,BitVec.ofNat_add];rfl,eb.trans eu⟩

end Heap
end GWBasic.Proofs.Text.Expression.Symbols
