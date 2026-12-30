import GWBasic.Proofs.Text.Files.Model

namespace GWBasic.Proofs.Text.Files

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)

open Interactive.Entry (encoded)

variable {w : Spec.Workspace} {env : Spec.Environment} {m : MachineState}

theorem list_ok : LineOK (encoded "LIST") := by
  constructor
  · decide
  · change ∀ b ∈ ([76,73,83,84] : List UInt8), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl) <;> decide

private theorem all_lines {shadow} (table : Table w shadow) :
    w.range {} = w.lines := by
  obtain ⟨ls,src,dst⟩ := table.rows
  apply List.filter_eq_self.mpr
  intro l mem
  rw [src] at mem
  obtain ⟨r,inList,rfl⟩ := List.mem_map.mp mem
  have bound : r.source.number ≤ 65529 :=
    table.valid.number r.encoded (by rw [dst]; exact List.mem_map.mpr ⟨_,inList,rfl⟩)
  change (decide (0 ≤ r.source.number) && decide (r.source.number ≤ 65529)) = true
  simp [bound]

private theorem count (ls : List Spec.Line) (n : Nat) :
    n + ls.length ≤ ls.foldl (fun k l => k + 3 + Spec.textSize l.body) n := by
  induction ls generalizing n with
  | nil => exact Nat.le_refl _
  | cons l ls ih =>
    rw [List.foldl_cons, List.length_cons]
    exact Nat.le_trans (by omega) (ih (n + 3 + Spec.textSize l.body))

theorem Fits.length (h : Fits w env m) : w.lines.length ≤ programCapacity.toNat := by
  obtain ⟨_,_,_,saved⟩ := h
  have size := saved.fits
  have lower : 0 + w.lines.length ≤ Spec.textUsed w.lines := count _ _
  change w.lines.length ≤ 60300
  omega

def source (env : Spec.Environment) (w : Spec.Workspace) (pending : Spec.Pending)
    (ls : List Spec.Line) :=
  Spec.Session.lift env
    (Spec.listLines .terminal ((Runtime.initial env).state w pending) none ls)

theorem list_command (h : Fits w env m) :
    command w env (encoded "LIST") = source env w (.submit (encoded "LIST")) w.lines := by
  obtain ⟨_,_,_,saved⟩ := h
  rw [← all_lines saved.table]
  rfl

theorem decode (s : String) : String.fromUTF8? ⟨(encoded s).toArray⟩ = some s := by
  rw [encoded,Array.toArray_toList]
  cases s with
  | ofByteArray bs valid =>
    change String.fromUTF8? bs = _
    rw [String.fromUTF8?, dite_eq_left valid]
    rfl

end GWBasic.Proofs.Text.Files
