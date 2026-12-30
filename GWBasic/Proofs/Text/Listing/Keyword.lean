import GWBasic.Proofs.Text.Listing.Words
import GWBasic.Proofs.Text.Listing.Load
import GWBasic.Proofs.Text.Listing.Piece

/-! The two kinds of keyword share the same assembly table. The
printer falls through the entire table for ordinary characters. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing

open Core AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword)
open Flow (packed size head address size_cons head_cons)
open Text.Control (Tokens)
open Text.Record (unpack unpackToken)
open Store.Extended (CodeOK tag printable_byte)

variable {m t : CPU.State} {stop gas reserve : Nat} {xs ys : Code} {x : Token}

open Display (Printable)

theorem append_output (xs ys : List UInt8) (rest : Outcome) :
    output (xs ++ ys) rest = output xs (output ys rest) := List.foldr_append

theorem word {b : UInt8} {name : String} (buf : Buffer stop xs m)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (val : m.get .X1 = CPU.widen b)
    (matched : (lookup b dictionary).map (·.word) = some name)
    (budget : reserve + 164 ≤ gas) :
    Written m xs stop reserve (name ++ suffix name (head xs)) (segment gas textpc%L.listToken m) := by
  obtain ⟨j,rfl⟩ : ∃ j, gas = j+19+2*dictionary.length :=
    ⟨gas-129,by rw [show dictionary.length = 55 by decide]; omega⟩
  have count : dictionary.length = 55 := by decide
  obtain ⟨g,a,left,fr,run⟩ := table.run short val j
  cases eq : lookup b dictionary with
  | none => rw [eq] at matched; contradiction
  | some k =>
    rw [eq] at run matched
    obtain rfl := Option.some.inj matched
    obtain ⟨v,rfl⟩ := splitGas g 35
    obtain ⟨u,t,lo,spacing,keep⟩ :=
      following (buf.keep fr.mem) ((fr.reg _ (by decide)).trans pos) k.word v
    have whole := (fr.weaken (by decide)).trans keep
    have good : ∀ q ∈ dictionary, Printable (encoded q.word) := by unfold Printable; decide +kernel
    have lettersOk := good k (List.mem_of_find?_eq_some eq)
    have suffixOk : Printable (encoded (suffix k.word (head xs))) := by
      unfold suffix extra
      split
      · unfold Printable;decide
      · split <;> unfold Printable <;> decide
    refine ⟨u,t,by omega,?_,Scratch.frame whole,(whole.reg _ (by decide)).trans pos,?_⟩
    · change segment _ _ _ = output (encoded k.word) (segment _ (finish k.word) _) at run
      rw [run,spacing,encoded_append,append_output]
    · rw [encoded_append];exact lettersOk.append suffixOk

theorem keyword {k : Keyword} (buf : Buffer stop xs m)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (val : m.get .X1 = CPU.widen (tag (.keyword k)))
    (budget : reserve + 164 ≤ gas) :
    Written m xs stop reserve (piece (.keyword k) xs) (segment gas textpc%L.listToken m) := by
  have spell : (lookup (tag (.keyword k)) dictionary).map (·.word) = some k.spelling ∧
      bare k.spelling = false := by cases k <;> decide +kernel
  have result := word buf pos val spell.1 budget
  simpa only [piece,suffix,spell.2,Bool.false_and,Bool.false_eq_true,↓reduceIte] using result

theorem reserved {c : Char} (buf : Buffer stop xs m)
    (valid : Tokens (.char c :: xs)) (high : ¬ c.toNat ≤ 126)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (val : m.get .X1 = CPU.widen c.toNat.toUInt8)
    (budget : reserve + 164 ≤ gas) :
    Written m xs stop reserve (piece (.char c) xs) (segment gas textpc%L.listToken m) := by
  have table : ∀ b : UInt8, Text.Statement.marker b →
      (lookup b dictionary).map (·.word) =
        some (Spec.expand (Text.Record.expandByte (Char.ofNat b.toNat))) := by decide +kernel
  have found := table c.toNat.toUInt8 ((valid.known c (by simp)).resolve_left high)
  rw [Text.Statement.char_code valid.ok] at found
  rw [piece,ite_eq_right high]
  exact word buf pos val found budget


end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing
