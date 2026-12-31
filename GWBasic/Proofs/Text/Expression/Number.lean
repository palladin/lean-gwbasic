import GWBasic.Proofs.Text.Expression.NumberLoad
import GWBasic.Proofs.Text.Expression.NumberSource
import GWBasic.Proofs.Text.Expression.Finish

/-! Numeric literals enter at the byte tag for an integer, single or
double. The corresponding decoder returns to the common operand exit. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineState)
open Interactive.Entry.Flow (packed)
open Statement (Fragment Cursor)
open Control (Tokens)
open Spec (Code spaces)
open Interactive.Entry.Packed (Holds)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {st : Stack}
  {r : Fragment} {xs : Code} {P : Invariant} {last : Nat} {n need : Nat}

namespace Number

open Spec (NumericType Value)
open Interactive.Entry (leading)
open Control.Reference (keep)
open Temps (At Init)
open Interactive.Entry.Packed (width)
open Interactive.Entry.Flow (size_cons)
open Interactive.Entry.Scan.Extended (exec more region)

variable {v : Value}

def entry : NumericType → Int64
  | .integer => textpc%L.loadNumber
  | .single => textpc%L.singleToken
  | .double => textpc%L.doubleToken

theorem read (cur : Cursor last (packed (.numeric v :: xs)) s)
    (valid : Tokens xs) (init : Init s) (lo : need+71+leading (packed xs)*5 ≤ gas) :
    ∃ g t, need ≤ g ∧ exec gas (entry v.kind) s = exec g textpc%L.atomEnd t ∧
      Frame s t numberRegs ∧ Cursor last (packed (spaces xs)) t ∧ Holds t v := by
  cases v with
  | integer z => exact load cur valid init.width (by omega)
  | single f =>
    obtain ⟨j,rfl⟩ := splitGas gas 2
    have fr : Frame s (s.put .X15 4) [.X15] := Frame.refl.put (by decide)
    obtain ⟨g,t,left,run,ft,here,val⟩ := load (keep cur fr) valid
      (by rw [get_put,ite_eq_left rfl];rfl) (by omega : need+69+leading (packed xs)*5 ≤ j)
    rw [Value.kind,entry,more (textstep%L.singleToken _),more (textstep%L.singleToken_4 _)]
    exact ⟨g,t,left,run,(fr.weaken (by decide)).trans ft,here,val⟩
  | double f =>
    obtain ⟨j,rfl⟩ := splitGas gas 1
    have fr : Frame s (s.put .X15 8) [.X15] := Frame.refl.put (by decide)
    obtain ⟨g,t,left,run,ft,here,val⟩ := load (keep cur fr) valid
      (by rw [get_put,ite_eq_left rfl];rfl) (by omega : need+69+leading (packed xs)*5 ≤ j)
    rw [Value.kind,entry,more (textstep%L.doubleToken _)]
    exact ⟨g,t,left,run,(fr.weaken (by decide)).trans ft,here,val⟩

theorem physical (h : At n (entry v.kind) s m) (cur : Cursor last (packed (.numeric v :: xs)) s)
    (valid : Tokens xs) (init : Init s) (lo : need+71+leading (packed xs)*5 ≤ gas) :
    ∃ g t u, need ≤ g ∧ Frame s t numberRegs ∧ At n textpc%L.atomReady t u ∧
      CPU.PreservesUpper m.data u.data ∧ Cursor last (packed (spaces xs)) t ∧ Holds t v ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨g,t,le,path,fr,here,held⟩ := read cur valid init lo
  have final : region.cut textpc%L.atomEnd = true := by decide +kernel
  obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := region) h.rep (path.trans (Block.exit final g t))
  exact ⟨g,t,u,le,fr,⟨rep,h.area.upper kept⟩,kept,here,held,same⟩

open Spec.Session (perform)

theorem primary {fuel : Nat} (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n (.numeric v::xs) (entry v.kind) s m)
    (init : Init s) (enough : budget st (.numeric v::xs) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st (.numeric v::xs) pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.primary w (fuel+1) (args (.numeric v::xs))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨input,used,start⟩ := source h.input
  have tokens := h.input.toTail.toTokens.tail
  have lt := used.shorter
  have pay : budget st (spaces xs)+71+leading (packed xs)*5 ≤ gas := by
    have len := tokens.length
    unfold budget at enough ⊢
    rw [size_cons] at enough
    omega
  obtain ⟨g,t,u,le,fr,atEnd,upper,here,val,eq⟩ := physical h.machine h.cursor tokens init pay
  have result := h.advance fr atEnd (.upper upper) input here (by have := h.capacity;omega)
  rw [eq,start,Spec.Expression.primary]
  · have ret : ValueAt st.floor n t u.data (.num v) := ⟨.num val,fun _ => nofun⟩
    have next := cont used result ret le
    rw [trimmed tokens] at next
    exact next
  all_goals simp

end Number
end GWBasic.Proofs.Text.Expression
