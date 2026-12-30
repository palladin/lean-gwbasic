import GWBasic.Proofs.Text.Control.Invalid
import GWBasic.Proofs.Text.Control.Advance
import GWBasic.Proofs.Text.Statement.Data

/-! Stored DATA uses the shared quoted field scanner. At the end
of the line the cursor points exactly at the record terminator. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry.Flow (Shape)
open Interactive.Entry.Flow.Lexical (field)
open Statement (handler body Cursor normalized physical semantic Rest)
open Statement.Data
open Record (unpack)

variable {w packed : Spec.Workspace} {env : Runtime} {P : Invariant}

theorem data_correct (cmd : Running w env packed) (h : handler (body cmd.row) = .data) :
    Matches (Related P) cmd.spec cmd.run := by
  obtain ⟨xs,start,tokens⟩ := starts (k := .data) cmd.ok h
  have cur := cmd.cursor
  have parsed := semantic cmd.ok
  have atData := cmd.live
  rw [h] at atData
  rw [physical cmd.ok,start] at cur
  rw [start] at parsed
  have shape := cmd.row.shape.separators
  rw [parsed] at shape
  have fields : Shape (field false) (unpack xs) := Shape.step shape
  change Cursor (stop cmd.pre cmd.row.origin) (keywordByte .data :: xs.flatMap tokenBytes) cmd.cpu at cur
  have bound := tokens_le xs
  have gas : 1500000 + 9 * xs.length + 9 ≤ cmd.gas := by
    have := cur.fits
    have len := cur.size
    rw [List.length_cons] at len
    have ge := cmd.enough
    unfold Statement.reserve at ge
    omega
  obtain ⟨pc,g,t,lo,fr,found,path⟩ := scan false (Screen.dataStart (start ▸ cmd.row.begins.skip : Screen.Begins (.keyword .data :: xs))) tokens.ok fields cur gas
  obtain ⟨u,rep,upper,_,run⟩ := Block.reaches atData.here.rep path
  have live := atData.move fr rep upper
  have column := (fr.reg _ (by decide)).trans cmd.column
  have mode := (fr.reg _ (by decide)).trans cmd.mode
  have frames := cmd.frames.same fr.mem
  change Matches _ cmd.command.spec _
  rw [specification cmd.command start,Running.run,run]
  cases found with
  | endLine done cursor =>
    rw [done]
    exact end_line (xs := []) live cmd.position mode column frames (by simp [Interactive.Entry.Store.Extended.CodeOK])
      cursor (.statement cmd.positionAt) (by simp;omega)
  | @separator ys suffix align valid inv cursor =>
    have tail : List.IsSuffix xs cmd.row.encoded.body := by
      have sub : List.IsSuffix (normalized cmd.row) cmd.row.encoded.body := List.dropWhile_suffix _
      rw [start] at sub
      exact (List.suffix_cons _ _).trans sub
    have edge : Rest cmd.row (.char ':' :: ys) (rest false xs) :=
      ⟨suffix.trans tail,valid,inv,.inl align,.inr (.inr ⟨_,rfl⟩)⟩
    exact afterStatement edge cmd.ok live cmd.position ((fr.reg _ (by decide)).trans cmd.base) mode
      ((fr.reg _ (by decide)).trans cmd.number) column frames cursor (.statement cmd.positionAt)
      (by have := cursor.size;have := cursor.fits;omega)

end GWBasic.Proofs.Text.Control
