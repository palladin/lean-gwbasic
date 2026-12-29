import GWBasic.Proofs.Interactive.Listing.Text

/-! Detokenize by walking records once. A numeric payload has its
own reader, and is never examined for delimiters or keywords. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)
open Spec (Keyword Token)
open Display (Printable)
open Store (tag CodeOK)

namespace Listing

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

variable {reserve : Nat} {x : Token} {mode : ContextMode}

def Numbers : Prop := ∀ {gas reserve stop xs m mode v},
    Buffer stop (.numeric v :: xs) m → Lexical.allowed mode (.numeric v) xs →
    m.get .X4 = .ofNat 64 (address stop (.numeric v :: xs)+1) →
    reserve + 1900 * tokenWeight (.numeric v) ≤ gas + 15 →
    Written m xs stop reserve (v.magnitudeText true) (segment gas (numericEntry v) m)

theorem one (numbers : Numbers) (buf : Buffer stop (x :: xs) m) (ok : Lexical.allowed mode x xs)
    (pos : m.get .X4 = .ofNat 64 (address stop (x :: xs)+1))
    (val : m.get .X1 = CPU.widen (head (x :: xs)))
    (budget : reserve + 1900 * tokenWeight x ≤ gas + 15) :
    Written m xs stop reserve (text x xs) (segment gas (tokenEntry x) m) := by
  have move := buf.step
  rw [head_cons] at val
  cases x with
  | numeric v => exact numbers buf ok pos budget
  | keyword k =>
    rw [show address stop (.keyword k :: xs)+1 = address stop xs from move] at pos
    exact keyword (buf.suffix (List.suffix_cons _ _)) ok.2 pos val (by simp [tokenWeight] at budget; omega)
  | char c =>
    rw [show address stop (.char c :: xs)+1 = address stop xs from move] at pos
    exact character (buf.suffix (List.suffix_cons _ _)) (buf.ok c (by simp)) pos val (by simp [tokenWeight] at budget; omega)
  | hex =>
    rw [show address stop (.hex :: xs)+1 = address stop xs from move] at pos
    exact hex pos (by simp [tokenWeight] at budget; omega)
  | octal =>
    rw [show address stop (.octal :: xs)+1 = address stop xs from move] at pos
    exact octal pos (by simp [tokenWeight] at budget; omega)

theorem body (numbers : Numbers) (shape : Shape mode xs) (buf : Buffer stop xs m)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (budget : reserve + 15 + 1900 * weight xs ≤ gas) :
    ∃ g t, reserve ≤ g ∧ segment gas pc%L.listBody m =
        Trace.emit (encoded (Spec.expand xs)) (segment g pc%L.listEol t) ∧
      Saved m t ∧ t.get .X4 = .ofNat 64 (stop+1) ∧ Printable (encoded (Spec.expand xs)) := by
  induction xs generalizing gas m mode with
  | nil =>
    obtain ⟨k, rfl⟩ := splitGas gas 15
    obtain ⟨g, t, left, run, fr, idx, _⟩ := readTag buf pos k
    exact ⟨g, t, by omega, run, Scratch.frame fr, idx, by unfold Printable; decide⟩
  | cons x xs ih =>
    rw [weight_cons] at budget
    obtain ⟨k, rfl⟩ := splitGas gas 15
    obtain ⟨g, a, lo, test, fr, idx, val⟩ := readTag buf pos k
    obtain ⟨u, b, spare, out, saved, ptr, first⟩ := one (gas := g) (reserve := reserve + 15 + 1900 * weight xs)
      numbers (buf.keep fr.mem) shape.head idx val (by omega)
    have keep : Saved m b := (Scratch.frame fr).trans saved
    have tail := keep.buffer (by decide) (buf.suffix (List.suffix_cons _ _))
    obtain ⟨j, t, left, run, rest, done, ok⟩ := ih shape.step tail ptr spare
    rw [expand, encoded_append]
    refine ⟨j, t, left, ?_, keep.trans rest, done, first.append ok⟩
    exact test.trans (out.trans (by rw [run, ← Trace.append]))

end Listing

end GWBasic.Proofs.Interactive.Entry.Flow
