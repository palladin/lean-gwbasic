import GWBasic.Proofs.Text.Listing.Characters
import GWBasic.Proofs.Text.Listing.Numbers

/-! Detokenization of an entire record, with a bound in terms of the
source length. Each step reads a tag and advances across its payload. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing

open Core AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword)
open Flow (packed size head address size_cons head_cons)
open Text.Control (Tokens)
open Text.Record (unpack unpackToken)
open Store.Extended (CodeOK tag printable_byte)

variable {m t : CPU.State} {stop gas reserve : Nat} {xs ys : Code} {x : Token}

open Flow (Shape ContextMode tokenWeight weight)
open Text.Listing (After)
open Display (Printable)

variable {mode : ContextMode}

theorem one (buf : Buffer stop (x :: xs) m)
    (shape : Shape mode (unpack (x :: xs)))
    (pos : m.get .X4 = .ofNat 64 (address stop (x :: xs)+1))
    (val : m.get .X1 = CPU.widen (head (x :: xs)))
    (budget : reserve + 1900 * tokenWeight x ≤ gas + 15) :
    Written m xs stop reserve (piece x xs) (segment gas (tokenEntry x) m) := by
  have move := buf.step
  rw [head_cons] at val
  cases x with
  | numeric v =>
    change Shape mode (.numeric v :: unpack xs) at shape
    exact numbers buf shape.head pos budget
  | keyword k =>
    rw [show address stop (.keyword k :: xs)+1 = address stop xs from move] at pos
    exact keyword buf.tail pos val (by simp [tokenWeight] at budget; omega)
  | char c =>
    rw [show address stop (.char c :: xs)+1 = address stop xs from move] at pos
    simp [tokenWeight] at budget
    by_cases small : c.toNat ≤ 126
    · rw [piece,ite_eq_left small]
      exact character buf.tail ⟨(buf.tokens.ok c (by simp)).1,small⟩ pos val (by omega)
    · exact reserved buf.tail buf.tokens small pos val (by omega)
  | hex =>
    rw [show address stop (.hex :: xs)+1 = address stop xs from move] at pos
    exact hex pos (by simp [tokenWeight] at budget; omega)
  | octal =>
    rw [show address stop (.octal :: xs)+1 = address stop xs from move] at pos
    exact octal pos (by simp [tokenWeight] at budget; omega)

theorem body (shape : Shape mode (unpack xs)) (after : After xs) (buf : Buffer stop xs m)
    (pos : m.get .X4 = .ofNat 64 (address stop xs))
    (budget : reserve + 15 + 1900 * weight (unpack xs) ≤ gas) :
    ∃ g t, reserve ≤ g ∧ segment gas textpc%L.listBody m =
        output (encoded (Spec.expand (Text.Listing.layout xs))) (segment g textpc%L.listEol t) ∧
      Saved m t ∧ t.get .X4 = .ofNat 64 (stop+1) ∧ Printable (encoded (Spec.expand (Text.Listing.layout xs))) := by
  induction xs generalizing gas m mode with
  | nil =>
    obtain ⟨k, rfl⟩ := splitGas gas 15
    obtain ⟨g, t, left, run, fr, idx, _⟩ := readTag buf pos k
    exact ⟨g, t, by omega, run, Scratch.frame fr, idx, by unfold Printable; decide⟩
  | cons x xs ih =>
    have cost := Text.Listing.cost buf.tokens
    obtain ⟨k, rfl⟩ := splitGas gas 15
    obtain ⟨g, a, lo, test, fr, idx, val⟩ := readTag buf pos k
    obtain ⟨u,b,spare,out,saved,ptr,first⟩ := one (gas := g)
      (reserve := reserve + 15 + 1900 * weight (unpack xs))
      (buf.keep fr.mem) shape idx val (by omega)
    have keep : Saved m b := (Scratch.frame fr).trans saved
    obtain ⟨_,tail⟩ := Text.Listing.tail_shape (t := x) (xs := xs) shape
    obtain ⟨j,t,left,run,rest,done,ok⟩ := ih tail after.tail (buf.tail.saved keep) ptr spare
    rw [expand buf.tokens shape after,encoded_append]
    refine ⟨j,t,left,?_,keep.trans rest,done,first.append ok⟩
    exact test.trans (out.trans (by rw [run,← append_output]))


end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing
