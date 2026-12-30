import GWBasic.Proofs.Text.Control.SourceAt
import GWBasic.Proofs.Text.Control.Path

/-! A statement argument is an actual suffix of its line. Once all
its tokens have been consumed, the source splitter and the assembly
cursor must point to the same continuation. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry (Frame Context located)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (Shape packed head splitArgs)
open Statement (Fragment normalized handler Cursor Rest delimiter)
open Record (unpack)
open Spec (Code Token spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Spec.Environment} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas last : Nat}
  {r : Fragment} {xs ys : Code} {pc dst : Int64} {P : Invariant}

structure Tail (r : Fragment) (xs : Code) : Prop extends Tokens xs where
  suffix : List.IsSuffix xs r.encoded.body
  shape : Shape .code (unpack xs)

theorem Tail.start (ok : CodeOK r.encoded.body) : Tail r (normalized r) := by
  have shape := r.shape.separators
  rw [Statement.semantic ok] at shape
  have suf : List.IsSuffix (normalized r) r.encoded.body := List.dropWhile_suffix _
  exact ⟨⟨ok.sub suf.subset,((Statement.valid r.origin).sub r.suffix.subset).sub suf.subset⟩,suf,shape⟩

theorem Tail.drop {t : Token} (h : Tail r (t::xs)) (shape : Shape .code (unpack xs)) :
    Tail r xs :=
  ⟨h.toTokens.tail,List.IsSuffix.trans (show List.IsSuffix xs (t::xs) from ⟨[t],rfl⟩) h.suffix,shape⟩

theorem Tail.spaced (h : Tail r xs) : Tail r (spaces xs) := by
  have shape := h.shape.spaces
  rw [h.source] at shape
  exact ⟨h.rest,List.IsSuffix.trans (List.dropWhile_suffix _) h.suffix,shape⟩

theorem Tail.finish (h : Tail r xs) (aligned : Screen.Aligned xs) (done : delimiter (head xs)) :
    Rest r xs (splitArgs (unpack xs)).2 := by
  cases xs with
  | nil => exact ⟨h.suffix,h.shape,rfl,.inl aligned,.inl rfl⟩
  | cons t xs =>
    rw [head,packed,Statement.first_token,Statement.delimiter_tag h.ok] at done
    rcases done with rfl|rfl
    · exact ⟨h.suffix,h.shape,rfl,.inl aligned,.inr (.inl ⟨xs,rfl⟩)⟩
    · have step : Shape .code (Token.char ':' :: unpack xs) := h.shape
      exact ⟨h.suffix,step.step.separators,(Statement.skip_source h.ok.tail).symm,.inl aligned,.inr (.inr ⟨xs,rfl⟩)⟩

end GWBasic.Proofs.Text.Control
