import GWBasic.Proofs.Text.Assignment.Value
import GWBasic.Proofs.Text.Expression.Symbols.Heap.Byte

/-! Copy one byte from the temporary string area into its permanent slot, including byte zero for the length. -/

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


abbrev data (x : String) := payload (.str x)

theorem dataSize (x : String) : (data x).length = x.length + 1 := by
  simp [data,payload,Variables.chars,String.length_toList]

theorem fetch (slot : StringAt d word x) (lt : j < (data x).length) :
    High.HasByte d (Expression.address word + .ofNat 64 j) (data x)[j] := by
  cases j with
  | zero =>
    rw [show (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero]
    exact slot.length
  | succ j =>
    exact slot.chars j (Nat.lt_of_succ_lt_succ lt)

theorem copy (h : At n textpc%L.copyText s m) (slot : StringAt m.data word x)
    (lt : j < (data x).length) (fit : pos+256 ≤ 65536)
    (src : s.get .X17 = Expression.address word) (dst : s.get .X19 = .ofNat 64 pos)
    (idx : s.get .X20 = .ofNat 64 j) (gas : Nat) :
    ∃ t u, Writes s t (pos+j) [(data x)[j]] regs ∧ At n textpc%L.copyText_8 t u ∧
      t.get .X17 = Expression.address word ∧ t.get .X19 = .ofNat 64 pos ∧
      t.get .X20 = .ofNat 64 j ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have act := Temps.loadIndexed (pc:=textpc%L.copyText) (show CPU.DataRep s m.data from h.rep.state.data.pc s.pc) .X0 .X17 .X20
    (by rw [src,idx]) (fetch slot lt)
  obtain ⟨a,ha,ka,ea⟩ := h.assign (r:=.X0) (v:=CPU.widen (data x)[j]) act (gas+1)
  let q := s.put .X0 (CPU.widen (data x)[j])
  have fr : Frame s q [.X0] := Frame.refl.put (by decide)
  have addr : q.get .X19 + q.get .X20 = .ofNat 64 (pos+j) := by
    rw [fr.reg _ (by decide),fr.reg _ (by decide),dst,idx,BitVec.ofNat_add]
  have byte : CPU.byte (q.get .X0) = (data x)[j] := by rw [get_put,ite_eq_left rfl,byte_widen]
  have := slot.short
  have := dataSize x
  obtain ⟨b,hb,kb,eb⟩ := Heap.indexed ha addr (by omega) byte gas
  exact ⟨_,b,(Writes.byte _).before (fr.weaken (by decide)),hb,
    (fr.reg _ (by decide)).trans src,(fr.reg _ (by decide)).trans dst,(fr.reg _ (by decide)).trans idx,
    ka.trans kb,ea.trans eb⟩

end GWBasic.Proofs.Text.Assignment
