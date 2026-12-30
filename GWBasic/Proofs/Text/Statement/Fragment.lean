import GWBasic.Proofs.Text.Statement.Separators
import GWBasic.Proofs.Text.Statement.Boundary
import GWBasic.Proofs.Interactive.Lexical.Scan

/-! A continuation identifies a suffix of an original source record and
its physical representation. Rest keeps the unconsumed delimiter. -/

namespace GWBasic.Proofs.Text.Statement

open Interactive
open Record (unpack)
open Spec (Code Token)
open Spec.Parser (skipSeparators)

def code (row : Row) := row.encoded.body.flatMap tokenBytes
/-- A statement can start anywhere in the current record. The original
line stays in memory. Parsing starts in code mode at the current suffix. -/
structure Fragment where
  origin : Row
  source : Spec.Line
  encoded : Spec.Line
  suffix : List.IsSuffix encoded.body origin.encoded.body
  inverse : Record.unpack encoded.body = source.body
  shape : Interactive.Entry.Flow.Shape .code source.body
  begins : Screen.Begins encoded.body

def Fragment.whole (r : Row) : Fragment :=
  ⟨r,r.source,r.encoded,⟨[],rfl⟩,Record.row r,
    (Interactive.Entry.Flow.Lexical.loop _ _ _ Spec.textKeywords).shape,.inl
      ⟨r.text.length,false,Interactive.Entry.Reader.chars r.text,by
        intro c mem
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
        rw [Interactive.Entry.Store.Printable, Interactive.Entry.Reader.char_code]
        exact r.legal.printable b hb,rfl⟩⟩

def body (row : Fragment) := skip (row.encoded.body.flatMap tokenBytes)

def Fragment.bytes (row : Fragment) := row.encoded.body.flatMap tokenBytes
def Fragment.stop (row : Fragment) := 61440 + (code row.origin).length
def Fragment.position (row : Fragment) : Spec.Cursor := ⟨none,row.source.body,[]⟩

structure Rest (orig : Fragment) (xs src : Code) : Prop where
  suffix : List.IsSuffix xs orig.encoded.body
  shape : Interactive.Entry.Flow.Shape .code src
  inverse : unpack (skipSeparators xs) = src
  begins : Screen.Begins xs
  boundary : xs = [] ∨ (∃ ys, xs = .char '\'' :: ys) ∨ ∃ ys, xs = .char ':' :: ys

variable {row : Fragment} {xs src : Code}

def Rest.fragment (h : Rest row xs src) : Fragment :=
  ⟨row.origin, ⟨row.source.number,src,none⟩, ⟨row.encoded.number,skipSeparators xs,none⟩,
    List.IsSuffix.trans (List.dropWhile_suffix _) (h.suffix.trans row.suffix),h.inverse,h.shape,h.begins.skip⟩

end GWBasic.Proofs.Text.Statement
