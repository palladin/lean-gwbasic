import GWBasic.Proofs.Text.Runtime
import GWBasic.Proofs.Text.Defaults.Bytes
import GWBasic.Proofs.Text.Saved

/-! A default changes future lookups. Existing scalar and named
variables, including variables of the old type, stay in memory. -/

namespace GWBasic.Proofs.Text.Defaults

open AArch64 Interactive
open Kraken.AArch64 (MachineData MachineState)

variable {s : CPU.State} {w shadow : Spec.Workspace} {env : Runtime}
  {m u : MachineState} {d e : MachineData} {i : Nat}

def addLetter (ds : List Char) (code : Nat) : List Char :=
  let c := Char.ofNat code
  if ds.contains c then ds else c :: ds

def update (env : Runtime) (i : Nat) :=
  {env with doubles := addLetter env.doubles (65+i)}

theorem contains (ds : List Char) (n : Nat) (c : Char) :
    (addLetter ds n).contains c = true ↔ c = Char.ofNat n ∨ ds.contains c = true := by
  unfold addLetter
  dsimp only
  split
  · rename_i h
    exact ⟨Or.inr,fun x => x.elim (fun eq => eq.symm ▸ h) id⟩
  · simp

theorem types (h : Variables.typeDefaults env s) (hi : i < 26) :
    Variables.typeDefaults (update env i) (write s i) := by
  intro j
  have eq : ∀ a b : Fin 26, Char.ofNat (65+a.val) = Char.ofNat (65+b.val) ↔ a.val = b.val := by
    decide +kernel
  unfold update
  dsimp only
  simp only [contains,eq j ⟨i,hi⟩]
  by_cases same : j.val = i
  · rw [same,ite_eq_left (.inl rfl)]
    exact changed _ _
  · rw [other _ hi (by omega) (by omega)]
    simpa [same] using h j

theorem heap (s : CPU.State) (hi : i < 26) : Variables.view (write s i) = Variables.view s := by
  funext j
  unfold Variables.view
  split
  · rename_i h
    exact other s hi (by omega) (by omega)
  · rfl

theorem saved (h : Saved w env shadow s m) (hi : i < 26)
    (upper : CPU.PreservesUpper m.data u.data) :
    Saved w (update env i) shadow (write s i) u := by
  have k := h.persistent.keep (Stable.upper upper) (by
    unfold Zero.Mapped
    rw [upper.memory _ _ (by decide) (by decide)]
    exact h.persistent.scratch)
  refine ⟨h.table,h.cells,h.fits,⟨k.scratch,k.mapped,k.guest,k.width,k.bar⟩,
    ?_,?_,types h.variables.types hi,?_,h.variables.segmentBound,h.variables.unique⟩
  · exact (upper.memory _ _ (by decide) (by decide)).trans h.variables.head
  · exact (upper.memory _ _ (by decide) (by decide)).trans h.variables.segment
  · rw [heap s hi];exact h.variables.bindings

end GWBasic.Proofs.Text.Defaults
