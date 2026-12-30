import GWBasic.Proofs.Interactive.Encoding
import GWBasic.AArch64.Interpreter.TextMode
import GWBasic.Spec.TextStorage

namespace GWBasic.Proofs.Text

open Interactive AArch64

/-- Only names at the start of a word can use the additional one-byte
tokens. A literal inside a quoted field or a comment stays literal. -/
def wordByte (ts : Spec.Code) : Option UInt8 :=
  match ts with
  | .char _ :: _ =>
    (Interpreter.textKeywords.find? (·.word == Spec.expand ts)).map (·.token.toUInt8)
  | _ => none

def chunkBytes (first : Char) (ts : Spec.Code) : List UInt8 :=
  match if first.isAlpha then wordByte ts else none with
  | some b => [b]
  | none => ts.flatMap tokenBytes

theorem chunkBytes_literal {first : Char} (h : first.isAlpha = false) (ts : Spec.Code) :
    chunkBytes first ts = ts.flatMap tokenBytes := by simp [chunkBytes, h]

theorem chunkBytes_size (first : Char) (ts : Spec.Code) :
    (chunkBytes first ts).length ≤ (ts.flatMap tokenBytes).length := by
  unfold chunkBytes
  split
  · rename_i b eq
    cases ts with
    | nil => simp [wordByte] at eq
    | cons t ts =>
      cases t with
      | char c => simp [tokenBytes]
      | _ => simp [wordByte] at eq
  · exact Nat.le_refl _

open Spec.Tokenizer

/-- Byte encoding along the specification's token boundaries. The
source tokenizer decides where a word, literal or comment ends. -/
def stream : Nat → Bool → List Char → List UInt8
  | 0, _, _ | _, _, [] => []
  | n+1, target, first :: rest =>
    let (tokens, tail, _) := chunk target first rest
    chunkBytes first tokens ++ stream n (nextMode target first tokens tail Spec.textKeywords) tail

theorem stream_size (fuel : Nat) (target : Bool) (cs : List Char) :
    (stream fuel target cs).length ≤
      ((scanLine.loop Spec.textKeywords fuel target cs).1.flatMap tokenBytes).length := by
  induction fuel generalizing target cs with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases cs with
    | nil => exact Nat.zero_le _
    | cons first rest =>
      rw [stream, scanLine.loop]
      dsimp only
      rw [List.flatMap_append, List.length_append, List.length_append]
      exact Nat.add_le_add (chunkBytes_size ..) (ih ..)

theorem literal_mode {first : Char} (h : first.isAlpha = false) (target : Bool)
    (ts : Spec.Code) (tail : List Char) :
    nextMode target first ts tail Spec.textKeywords = nextMode target first ts tail := by
  unfold nextMode
  split <;> simp [h]

end GWBasic.Proofs.Text
