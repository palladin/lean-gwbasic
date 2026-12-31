import GWBasic.Proofs.Text.Files.Model
import GWBasic.Proofs.Text.Files.Capture
import GWBasic.Proofs.Text.Listing.Resume

namespace GWBasic.Proofs.Text.Files

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)

section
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

end

open Interactive.Entry (encoded encoded_append)
open Interactive.Entry.Flow (output_append)
open AArch64.ProgramFile (capture collect)
open Control.Listing (waiting)

variable {P : Invariant} {w : Spec.Workspace} {env : Spec.Environment} {l : Spec.Line}
  {ls : List Spec.Line} {pending : Spec.Pending} {run : Cycle State} {n : Nat}

private theorem row (a : Answers P)
    (h : Matches (Related P) (source env w pending (l::ls)) run) (bs : List UInt8) :
    ∃ m, capture bs run = .ok (bs, .running none m) ∧
      Matches (Related P) (output (encoded (l.text ++ "\r\n"))
        (source env {w with current := l.number} (.listing none (l::ls)) ls))
        (Console.submitFile Console.image none m) := by
  simp only [source, Spec.listLines, Spec.poll, Spec.Session.lift, mapNext] at h
  cases h with
  | request _ rest =>
    rw [capture]
    rename_i k
    have next := rest false
    generalize k false = y at next ⊢
    change Matches _ (.pure (.next (waiting w (Runtime.initial env) none (l::ls)))) y at next
    cases next with
    | next rep =>
      obtain ⟨m,rfl,live⟩ := listing_inv a rep
      have step := Control.Listing.correct (P := P) live
      rw [Control.Listing.equation] at step
      refine ⟨_,rfl,?_⟩
      rw [encoded_append,output_append]
      exact step

private theorem finish (a : Answers P)
    (h : Matches (Related P) (source env w pending []) run) (text : String) :
    collect (Console.submitFile Console.image) (n+1) (encoded text).reverse run = .ok text := by
  change Matches _ (output (encoded "Ok\r\n") (.pure (.next (editing w env ⟨.editing, []⟩)))) run at h
  obtain ⟨editor,m,eq,_⟩ := captured a h (encoded text).reverse
  rw [collect,eq]
  change (match String.fromUTF8? ⟨(encoded text).reverse.reverse.toArray⟩ with
    | some s => Except.ok s
    | none => .error (Fault.cpu "Invalid LIST output")) = _
  rw [List.reverse_reverse,decode]

private theorem collected (a : Answers P)
    (h : Matches (Related P) (source env w pending ls) run)
    (bound : ls.length ≤ n) (text : String) :
    collect (Console.submitFile Console.image) (n+1) (encoded text).reverse run =
      .ok (text ++ String.join (ls.map fun line => line.text ++ "\r\n")) := by
  induction ls generalizing n w pending run text with
  | nil =>
    rw [List.map_nil, String.join_nil, String.append_empty]
    exact finish a h _
  | cons l ls ih =>
    cases n with
    | zero => simp at bound
    | succ n =>
      obtain ⟨m,step,line⟩ := row a h (encoded text).reverse
      obtain ⟨tail,more,out⟩ := writes line (encoded text).reverse
      have done := ih more (Nat.le_of_succ_le_succ bound) (text ++ (l.text ++ "\r\n"))
      rw [List.map_cons, String.join_cons, ← String.append_assoc]
      rw [collect, step]
      dsimp only
      rw [collect, out]
      rw [collect, encoded_append, List.reverse_append] at done
      exact done

/-- The buffered LIST has exactly the text produced by the independent
serializer. There is enough fuel for every row in any saved workspace. -/
theorem listing {m packed s} (model : Model P)
    (ready : Ready packed s m) (saved : Saved w env packed s m) :
    AArch64.ProgramFile.listing (Console.submitFile Console.image) m = .ok (Spec.Files.listing w) := by
  have fit : Fits w env m := ⟨_,_,ready,saved⟩
  have run := model.submit ready saved list_ok
  rw [list_command fit] at run
  have saved := collected model.answers run fit.length ""
  rw [String.empty_append] at saved
  exact saved

end GWBasic.Proofs.Text.Files
