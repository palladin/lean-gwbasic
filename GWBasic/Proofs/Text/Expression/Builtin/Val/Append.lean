import GWBasic.Proofs.Text.Expression.Builtin.Val.Classify

/-! A retained character extends page zero by exactly one byte. Skipped blanks leave the output cursor alone. -/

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


theorem append (h : At n (copyPC b) s m) (span : Span t u.data i x j out)
    (lt : j < x.length) (fr : Frame t s changes) (high : CPU.PreservesUpper u.data m.data)
    (idx : s.get .X3 = .ofNat 64 (j+1)) (byte : s.get .X0 = CPU.widen b) (gas : Nat) :
    ∃ g r v, gas ≤ g ∧ Memory s r ∧ At n textpc%L.copyValue r v ∧
      Span r v.data i x (j+1) (out ++ [b].filter takeByte) ∧ CPU.PreservesUpper m.data v.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal g (.running none v) := by
  have ptr := (fr.reg .X17 (by decide)).trans span.src
  have len := (fr.reg .X8 (by decide)).trans span.len
  have dst := (fr.reg .X2 (by decide)).trans span.dest
  have data := span.bytes.same fr.mem
  have bound := span.size
  have short := span.slot.short
  by_cases useByte : takeByte b
  · rw [copyPC,ite_eq_left useByte] at h
    simp only [List.filter_cons,useByte,ite_true,List.filter_nil]
    have low : CPU.byte (s.get .X0) = b := by rw [byte,Entry.byte_widen]
    obtain ⟨a,ha,ka,ea⟩ := Binary.lowStore h dst (by omega) low (gas+2)
    let w := s.write (.ofNat 64 out.length) b
    let r := w.put .X2 (w.get .X2 + 1)
    obtain ⟨d,hd,kd,ed⟩ := ha.step (textstep%L.copyValue_40 w) (gas+1)
    obtain ⟨v,last,k,eq⟩ := hd.step (textstep%L.copyValue_44 r) gas
    have mem : Memory s w := Memory.byte _ (by omega) _
    have endFrame : Frame w r [.X2] := Frame.refl.put (by decide)
    have shifted : bytesAt w 0 (out ++ [b]) := by
      simpa only [Nat.zero_add] using data.push (by omega) b
    have upper := ka.trans (kd.trans k)
    refine ⟨gas,r,v,Nat.le_refl _,mem.trans (.frame endFrame),last,
      ⟨span.slot.keep (high.trans upper),lt,by simp;omega,?_,?_,?_,?_,shifted.same rfl⟩,
      upper,ea.trans (ed.trans eq)⟩
    all_goals simp [r,w,get_put,get_write,ptr,len,idx,dst]
    simp only [BitVec.ofNat_add]
  · rw [copyPC,ite_eq_right useByte] at h
    simp only [List.filter_cons,useByte,Bool.false_eq_true,ite_false,List.filter_nil,List.append_nil]
    exact ⟨gas+3,s,m,by omega,.frame (Frame.refl (rs:=[])),h,
      ⟨span.slot.keep high,lt,by omega,ptr,len,idx,dst,data⟩,.refl _,rfl⟩

end GWBasic.Proofs.Text.Expression.Builtin.Val
