import GWBasic.Proofs.Text.Print.Using.Point

/-! One loop iteration emits a digit and possibly a point. It either returns to the loop or proceeds to the sign. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}


theorem finishDigit (h : At n textpc%L.fieldPut_16 s m)
    (state : State s ((z%10).digitChar::cs) neg places (i+1)) (value : Carry s (z/10))
    (count : i+1 ≤ 128) (short : places ≤ 24) (room : (part z i places ++ cs).length ≤ 128) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ At n (nextPC (z/10) (i+1) places) t u ∧
      State t (part z i places ++ cs) neg places (i+1) ∧ Carry t (z/10) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+9) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,fr,path⟩ := decideDigit state value count short
  obtain ⟨j,b,lo,hb,kb,eb⟩ := h.walk path (gas+4)
  have last := state.keep fr
  have carry : Carry a (z/10) := value.keep (fun r _ => fr.reg r (by simp))
  by_cases same : i+1 = places
  · rw [ite_eq_left same] at hb
    rw [part,ite_eq_left same] at room ⊢
    obtain ⟨g,rfl⟩ := splitGas j 4
    obtain ⟨t,u,ft,hu,buf,left,ku,eu⟩ := putPoint hb last carry
      (by simp only [List.length_append,List.length_cons,List.length_nil] at room ⊢;omega) g
    rw [nextPC,ite_eq_left (.inl (by omega))]
    exact ⟨g,t,u,by omega,(Scratch.frame fr).trans ft,hu,buf,left,kb.trans ku,eb.trans eu⟩
  rw [ite_eq_right same] at hb
  rw [part,ite_eq_right same]
  exact ⟨j,a,b,by omega,Scratch.frame fr,hb,last,carry,kb,eb⟩

theorem iteration (h : At n textpc%L.fixedFieldDigit s m)
    (state : State s cs neg places i) (value : Carry s z)
    (count : i < 128) (short : places ≤ 24) (room : (part z i places ++ cs).length ≤ 128) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ At n (nextPC (z/10) (i+1) places) t u ∧
      State t (part z i places ++ cs) neg places (i+1) ∧ Carry t (z/10) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+17) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have fit : cs.length < 128 := by
    rw [List.length_append,part] at room
    split at room <;> simp at room <;> omega
  obtain ⟨j,b,d,low,fr,hd,buf,carry,kd,ed⟩ := putDigit h state value fit (gas+9)
  obtain ⟨l,rfl⟩ := splitGas j 9
  obtain ⟨g,t,u,lo,ft,last,buf',left,ku,eu⟩ := finishDigit hd buf carry count short room l
  exact ⟨g,t,u,by omega,fr.trans ft,last,buf',left,kd.trans ku,ed.trans eu⟩


theorem loop (h : At n (nextPC z i places) s m) (state : State s cs neg places i) (value : Carry s z)
    (count : i ≤ cs.length) (short : places ≤ 24) (room : (remaining z i places ++ cs).length ≤ 128)
    (k : Nat) (fit : (remaining z i places).length ≤ k) (gas : Nat) :
    ∃ g t u j, gas ≤ g ∧ Safe s t ∧ At n textpc%L.fieldMore_8 t u ∧
      State t (remaining z i places ++ cs) neg places j ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+17*k) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction k generalizing s m cs z i gas with
  | zero =>
    have off : ¬live z i places := fun active => (Nat.not_lt_of_ge fit) (nonempty active)
    rw [done off]
    unfold live at off
    rw [nextPC,ite_eq_right off] at h
    exact ⟨_,s,m,i,by omega,Scratch.refl,h,state,.refl _,rfl⟩
  | succ k ih =>
    by_cases active : live z i places
    case neg =>
      rw [done active]
      unfold live at active
      rw [nextPC,ite_eq_right active] at h
      exact ⟨_,s,m,i,by omega,Scratch.refl,h,state,.refl _,rfl⟩
    have := nonempty active
    rw [nextDigit active,List.append_assoc] at room ⊢
    rw [nextDigit active,List.length_append] at fit
    rw [List.length_append] at room
    have pos : 0 < (part z i places).length := by unfold part;split <;> simp
    have bigger : i+1 ≤ (part z i places ++ cs).length := by rw [List.length_append];omega
    unfold live at active
    rw [nextPC,ite_eq_left active] at h
    obtain ⟨l,a,b,le,fa,hb,next,left,kb,eb⟩ := iteration h state value (by omega) short (by omega) (gas+17*k)
    obtain ⟨p,rfl⟩ := splitGas l (17*k)
    obtain ⟨g,t,u,j,lo,ft,hu,final,ku,eu⟩ := ih hb next left bigger
      (by rw [List.length_append];omega) (by omega) p
    exact ⟨g,t,u,j,by omega,fa.trans ft,hu,final,kb.trans ku,by rw [Nat.mul_succ,←Nat.add_assoc,eb,eu]⟩

end GWBasic.Proofs.Text.Print.Using
