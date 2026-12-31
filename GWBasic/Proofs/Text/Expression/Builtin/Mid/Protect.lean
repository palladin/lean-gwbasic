import GWBasic.Proofs.Text.Expression.Builtin.Mid.Span

/-! Keep the source string alive while evaluating either numeric argument and keep the two saved words disjoint. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Kraken.AArch64 (MachineState)
open Statement (Fragment)
open Spec (Code)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s : CPU.State} {m : MachineState} {r : Fragment} {xs : Code}
  {last : Nat} {n : Nat} {st : Stack}

namespace Builtin

variable {target : Int64} {x : String} {i : Word}

namespace Mid

variable {j first : Nat} {c : Context st dst .mid}

def retain (st : Stack) (i : Word) (x : String) : Stack :=
  {st with floor := max st.floor (i.toNat + 1), saved := (i,x) :: st.saved}

abbrev withText (c : Context st dst .mid) (i : Word) (x : String) :=
  Calls.localWord (retain c.stack i x) 40 (address i)

abbrev withFirst (c : Context st dst .mid) (i : Word) (x : String) (first : Nat) :=
  Calls.localWord (withText c i x) 48 (.ofNat 64 first)

theorem protect (h : Top w env shadow r loc lines last target st n xs pc s m)
    (bound : i.toNat < n) (slot : StringAt m.data i x) :
    Top w env shadow r loc lines last target (retain st i x) n xs pc s m := by
  have := h.stack.floor
  refine ⟨h.ok,h.input,h.source,h.active,h.cursor,h.counter,h.capacity,
    ⟨h.stack.bytes,h.stack.top,?_,?_,h.stack.native⟩,h.room,h.link,h.depth,h.saved⟩
  · simp only [retain];omega
  · intro j str mem
    change j.toNat < max st.floor (i.toNat+1) ∧ _
    rcases List.mem_cons.mp mem with eq|old
    · cases eq;exact ⟨by omega,slot⟩
    obtain ⟨lt,read⟩ := h.stack.saved _ _ old
    exact ⟨by omega,read⟩

theorem release (bounds : ∀ j str, (j,str) ∈ st.saved → j.toNat < st.floor)
    (h : Top w env shadow r loc lines last target (retain st i x) n xs pc s m) :
    i.toNat < n ∧ StringAt m.data i x ∧ Top w env shadow r loc lines last target st n xs pc s m := by
  obtain ⟨lt,slot⟩ := h.stack.saved i x List.mem_cons_self
  have floor : st.floor ≤ n := Nat.le_trans (Nat.le_max_left ..) h.stack.floor
  refine ⟨Nat.lt_of_lt_of_le lt h.stack.floor,slot,⟨h.ok,h.input,h.source,h.active,h.cursor,h.counter,
    h.capacity,⟨h.stack.bytes,h.stack.top,floor,?_,h.stack.native⟩,h.room,h.link,h.depth,h.saved⟩⟩
  intro j str mem
  have old := h.stack.saved j str (List.mem_cons_of_mem _ mem)
  exact ⟨bounds j str mem,old.2⟩

theorem free (c : Context st dst .mid) : Calls.Free (withText c i x) 48 := by
  intro j val mem
  rcases List.mem_cons.mp mem with now|prev
  · cases now;exact .inl (Nat.le_refl _)
  · exact Repeat.free c 48 (by decide) (by decide) j val prev

end Mid
end Builtin
end GWBasic.Proofs.Text.Expression
