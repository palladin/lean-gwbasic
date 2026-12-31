import GWBasic.Proofs.Text.Expression.Builtin.Str.Format
import GWBasic.Proofs.Text.Expression.StackMemory
import GWBasic.Proofs.Text.Expression.Builtin.Str.Start

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Flow (head size)
open Statement (Fragment body)
open Control (Correction)
open Spec (Code Datum)
open Temps (At Kept)
open Control.Reference (keep)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs : Code} {P : Invariant} {last : Nat} {a n : Nat} {v : Datum}
  {pending : Spec.Pending} {k : Success} {st : Stack}

namespace Builtin

variable {next : Int64} {rs : List XReg} {f : Fn} {c : Context st dst f} {target : Int64}
  {done : Action.Done Datum} {x : String} {i : Word}

namespace Str

open Interactive.Entry (Scratch encoded)

/-! The decimal formatter can overwrite X6 and X28 while a built-in owns the saved registers. -/

theorem waiting (h : Top w env shadow r loc lines last target c.stack n xs pc s m)
    (fr : Scratch 65408 s t fixed) (after : At (n+1) next t u) (kept : Kept n m.data u.data) :
    Waiting w env shadow r loc lines last c (n+1) xs next t u := by
  have := h.capacity
  have dep : 196608 + 256 + 128 * (args xs).length ≤ c.p := h.depth
  have offset := c.offset
  have low : Scratch 64000 s t Stack.statementRegs := fr.weaken (by decide) (by decide)
  refine ⟨h.ok,h.input,Stack.callerSource h.source low,
    Stack.callerActive h.active low after kept,?_,
    after.area.count, by omega,⟨?_,?_,Nat.le_succ_of_le h.stack.floor,?_,
    h.stack.native.keep kept⟩,h.room,by omega,h.saved.free (.kept kept) (.scratch low)⟩
  · have cur := h.cursor
    refine ⟨cur.fits,cur.size,low.low cur.data ?_,
      (fr.reg _ (by decide)).trans cur.ptr,(fr.reg _ (by decide)).trans cur.head⟩
    have := Stack.boundary h
    have := cur.size
    rw [List.length_append,List.length_singleton]
    omega
  · exact (fr.low h.stack.bytes (by have := Stack.limit h.room;omega)).same rfl
  · rw [get_put,ite_eq_left rfl];rfl
  · intro j str mem
    obtain ⟨lt,slot⟩ := h.stack.saved j str mem
    exact ⟨lt,kept.string (Nat.lt_of_lt_of_le lt h.stack.floor) slot⟩

/-! STR$ returns the sign followed by the same decimal characters as the specification, without a trailing blank. -/

theorem body (repair : Correction P) : Unary P .str := by
  intro w shadow env r loc lines last target dst st n xs s m v gas c pending done h val _ enough cont
  cases val.result with
  | @num x held =>
    have small : n < 256 := by have := h.capacity;omega
    have low := enough
    unfold budget at low
    obtain ⟨j,rfl⟩ := splitGas gas 3023
    obtain ⟨i,q,a,le,fr,ha,out,len,sign,ka,ea⟩ := format h.machine held j
    obtain ⟨k,rfl⟩ := splitGas i 21
    obtain ⟨l,y,d,more,fy,hd,init,idx,tag,kd,ed⟩ :=
      startCopy ha small out.bound out.bytes len sign k
    have bound := out.bound
    obtain ⟨g,rfl⟩ := splitGas l (6*((encoded x.magnitudeText).length-0)+1)
    obtain ⟨t,u,ft,last',fill,ku,eu⟩ := loop hd init out.nonempty g
    have saved := fr.trans ((Scratch.frame fy).trans (Scratch.frame ft))
    have wait := waiting h saved last' (((Kept.upper ka).trans kd).trans ku)
    rw [ea,ed,←Nat.add_assoc g,eu]
    apply cont wait _ (by omega)
    refine ⟨Returned.str ((ft.reg _ (by decide)).trans tag) ?_,?_⟩
    · rw [ft.reg _ (by decide),idx,content out.print]
      exact fill.result
    · intro str _
      have floor : st.floor ≤ n := h.stack.floor
      rw [ft.reg _ (by decide),idx,BitVec.toNat_ofNat];omega
  | str tag slot =>
    obtain ⟨j,rfl⟩ := splitGas gas 2
    have path := steps% L.numberString .. L.numberString_4 from s
    rw [ite_eq_left (by rw [Entry.compared_eq,tag];decide)] at path
    obtain ⟨g,u,le,last',ku,eq⟩ := h.machine.walk path j
    have top := h.move (Frame.refl.cmp (rs := [])) last' ku
    rw [eq]
    exact top.active.fail repair .typeMismatch pending (by unfold budget at enough;omega)

theorem correct (repair : Correction P) : Operation P .str :=
  unary repair rfl (body repair)

end Str
end Builtin
end GWBasic.Proofs.Text.Expression
