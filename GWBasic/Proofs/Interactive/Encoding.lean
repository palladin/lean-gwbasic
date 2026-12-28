import GWBasic.Spec.Source
import GWBasic.AArch64.Interpreter.Keywords

/-! The representation of tokenized BASIC lines shared by inspection and the storage proof. -/

namespace GWBasic.Proofs.Interactive

/-- The private token stream contains raw text outside numeric literals.
Use the published Kraken keyword table but define the storage layout here. -/
def keywordByte (k : Spec.Keyword) : UInt8 :=
  ((AArch64.Interpreter.keywords.find? (·.word == k.spelling)).map (·.token.toUInt8)).getD 0

def littleEndian (n width : Nat) : List UInt8 :=
  (List.range width).map (fun i => (n >>> (8 * i)).toUInt8)

def valueBytes : Spec.Value → List UInt8
  | .integer n => littleEndian n.toUInt16.toNat 2
  | .single n => littleEndian n.bits.toNat 4
  | .double n => littleEndian n.bits.toNat 8

def tokenBytes : Spec.Token → List UInt8
  | .keyword k => [keywordByte k]
  | .char c => [c.toNat.toUInt8]
  | .numeric v =>
    let marker : UInt8 := match v.kind with
      | .integer => 28
      | .single => 29
      | .double => 31
    marker :: valueBytes v
  | .hex => [12]
  | .octal => [11]

def record (line : Spec.Line) :=
  littleEndian line.number 2 ++ line.body.flatMap tokenBytes ++ [0]

end GWBasic.Proofs.Interactive
