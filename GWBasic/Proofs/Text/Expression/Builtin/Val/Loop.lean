import GWBasic.Proofs.Text.Expression.Builtin.Val.Append

/-! Induct over the remaining string length, including embedded zero and non-ASCII bytes. -/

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


theorem loop {s : CPU.State} {j : Nat} {m : MachineState} {out : List UInt8}
    (h : At n textpc%L.copyValue s m) (span : Span s m.data i x j out) (gas : Nat) :
    let data := out ++ ((Variables.chars x).drop j).filter takeByte
    ∃ g t u, gas ≤ g ∧ Memory s t ∧ At n textpc%L.valueStart t u ∧
      Span t u.data i x x.length data ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+12*(x.length-j)+2) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have pos := span.pos
  have size : (Variables.chars x).length = x.length := by simp [Variables.chars,String.length_toList]
  by_cases eq : j = x.length
  · subst j
    simp only [Nat.sub_self,Nat.mul_zero,Nat.add_zero,
      List.drop_eq_nil_of_le (Nat.le_of_eq size),List.filter_nil,List.append_nil]
    have path := steps% L.copyValue .. L.copyValue_4 from s
    rw [ite_eq_left (by simp [compared_eq,span.idx,span.len])] at path
    obtain ⟨g,u,le,last,k,x⟩ := h.walk path gas
    exact ⟨g,_,u,le,.frame (Frame.refl.cmp (rs:=[])),last,
      ⟨span.slot.keep k,span.pos,span.size,span.src,span.len,span.idx,span.dest,span.bytes⟩,k,x⟩
  have lt : j < (Variables.chars x).length := by omega
  let base := gas+12*(x.length-(j+1))+2
  obtain ⟨l,r,a,le,fr,hr,idx,val,ka,ea⟩ := read h span lt (base+3)
  obtain ⟨k,rfl⟩ := splitGas l 3
  obtain ⟨g,y,w,more,mem,hy,next,kw,ew⟩ := append hr span (by omega) fr ka idx val k
  obtain ⟨c,rfl⟩ := splitGas g (12*(x.length-(j+1))+2)
  obtain ⟨p,t,u,left,keep,last,final,ku,eu⟩ := loop hy next c
  rw [show gas+12*(x.length-j)+2 = base+3+9 by unfold base;omega,ea,ew,← Nat.add_assoc c,eu]
  refine ⟨p,t,u,by unfold base at le;omega,(Memory.frame fr).trans (mem.trans keep),
    last,?_,ka.trans (kw.trans ku),rfl⟩
  have rem := List.drop_eq_getElem_cons lt
  rw [rem]
  rw [List.append_assoc,←List.filter_append,List.singleton_append] at final
  exact final
termination_by x.length-j

end GWBasic.Proofs.Text.Expression.Builtin.Val
