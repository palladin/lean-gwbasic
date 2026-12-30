import GWBasic.Proofs.Text.Expression.Builtin.Val.Loop
import GWBasic.Proofs.Text.Expression.Builtin.FirstByte

/-! Terminate the filtered page and load either its first byte or the byte after a sign. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Val

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq compared_ge get_write)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At)
open Spec (Value)
open Interactive.Entry.Reader (chars char_code digit)
open Spec.Expression (valBlank)

variable {s t r : CPU.State} {pc dst : Int64} {gas cost need n j k p : Nat}
  {m u : MachineState} {rs : List XReg} {d e : MachineData} {i : Word}
  {v : Value} {x : String} {bs out tail : List UInt8} {b : UInt8} {neg : Bool}


structure InputAt (s : CPU.State) (j : Nat) (bs : List UInt8) : Prop where
  size : j + bs.length ≤ 255
  data : bytesAt s j (bs ++ [0])
  pos : s.get .X2 = .ofNat 64 j
  head : s.get .X1 = CPU.widen (bs.headD 0)

theorem InputAt.keep (h : InputAt s j bs) (fr : Frame s t rs)
    (a : XReg.X2 ∉ rs := by decide) (b : XReg.X1 ∉ rs := by decide) : InputAt t j bs :=
  ⟨h.size,h.data.same fr.mem,(fr.reg _ a).trans h.pos,(fr.reg _ b).trans h.head⟩

theorem terminate (h : At n textpc%L.valueStart s m)
    (ptr : s.get .X2 = .ofNat 64 j) (small : j < 256) (gas : Nat) :
    ∃ u, At n textpc%L.valueStart_4 (s.write (.ofNat 64 j) 0) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have mapped := data.mem (.ofNat 64 j) (by rw [BitVec.toNat_ofNat];omega)
  have run := Temps.storeZero (pc := textpc%L.valueStart) data .X25 .X2 (Binary.lowAddress h ptr) ⟨_,mapped⟩
  have same : High.writeByte m.data (.ofNat 64 j) 0 = Machine.transfer m.data (.ofNat 64 j) 0 := by
    unfold Machine.transfer
    rw [small_mask (by omega : j < 65536)];rfl
  rw [same] at run
  have kept := CPU.PreservesUpper.write m.data (.ofNat 64 j) 0
  exact ⟨_,⟨Zero.represents h.rep (data.write _ _) rfl (by decide +kernel),h.area.upper kept⟩,kept,
    Zero.internal gas h.rep run (by decide +kernel) (by exact nofun)⟩

theorem first (h : At n pc s m) (buf : bytesAt s j (bs ++ [0])) (small : j < 256) :
    Mem.loadBytes m.data.dmem (CPU.val m.data .X25 + .ofNat 64 j) 1 = some [bs.headD 0] := by
  have eq : s.read (.ofNat 64 j) = bs.headD 0 := by
    cases bs <;> exact (bytesAt.cons.mp buf).1
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have mapped := data.mem (.ofNat 64 j) (by rw [BitVec.toNat_ofNat];omega)
  rw [data.values,show s.get .X25 = 0#64 from h.rep.safe.base,BitVec.zero_add]
  rw [CPU.State.read,small_mask (by omega : j < 65536)] at eq
  rw [eq] at mapped
  exact mapped

verify_text L.valueStart_4 .. L.valueStart_4
verify_text L.consumeSign .. L.consumeSign

theorem start (h : At n textpc%L.valueStart s m) (span : Span s m.data i x x.length bs)
    (gas : Nat) :
    ∃ t u, Memory s t ∧ At n textpc%L.valueStart_12 t u ∧
      InputAt t 0 bs ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have small : bs.length < 256 := by have := span.size;have := span.slot.short;omega
  obtain ⟨a,ha,ka,ea⟩ := terminate h span.dest small (gas+2)
  let r := s.write (.ofNat 64 bs.length) 0
  let q := r.put .X2 0
  have buf : bytesAt q 0 (bs ++ [0]) := by
    have read : bytesAt r 0 (bs ++ [0]) := by simpa only [Nat.zero_add] using span.bytes.push (by omega) 0
    exact read.same rfl
  obtain ⟨d,hd,kd,ed⟩ := ha.step (textstep%L.valueStart_4 r) (gas+1)
  have front := first hd buf (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at front
  obtain ⟨u,last,k,eq⟩ := hd.assign (Block.byteLoad .X1 .X25 front) gas
  have fr : Frame r (q.put .X1 (CPU.widen (bs.headD 0))) [.X1,.X2] :=
    (Frame.refl.put (by decide)).put (by decide)
  refine ⟨_,u,(Memory.byte _ small _).trans (.frame fr),last,
    ⟨by omega,buf.same rfl,?_,?_⟩,ka.trans (kd.trans k),ea.trans (ed.trans eq)⟩
  all_goals simp [q,get_put]

theorem consume (h : At n textpc%L.consumeSign s m) (input : InputAt s 0 (b :: bs))
    (gas : Nat) :
    ∃ t u, Memory s t ∧ At n textpc%L.valueDigit t u ∧
      InputAt t 1 bs ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let q := s.put .X2 1
  have buf : bytesAt q 1 (bs ++ [0]) := ((bytesAt.cons.mp input.data).2).same rfl
  obtain ⟨a,ha,ka,ea⟩ := h.step (textstep%L.consumeSign s) (gas+1)
  have front := first ha buf (by decide)
  obtain ⟨u,last,k,eq⟩ := ha.assign (readFirst .X1 front) gas
  have fr : Frame s (q.put .X1 (CPU.widen (bs.headD 0))) [.X1,.X2] :=
    (Frame.refl.put (by decide)).put (by decide)
  refine ⟨_,u,.frame fr,last,⟨?_,buf.same rfl,?_,?_⟩,ka.trans k,ea.trans eq⟩
  · have := input.size;rw [List.length_cons] at this;omega
  all_goals simp [q,get_put]

end GWBasic.Proofs.Text.Expression.Builtin.Val
