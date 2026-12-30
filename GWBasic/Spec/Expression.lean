import GWBasic.Spec.Variables

/-! Typed expressions. The numeric operations reuse the same MBF evaluator
as the scalar parser. String operators work on bytes, before display encoding. -/
namespace GWBasic.Spec.Expression

open Action

inductive Infix where
  | arithmetic (op : Op)
  | power | andBits | orBits

def infix? (xs : Code) : Option (Nat × Infix × Code) := Id.run do
  if let .char '^' :: more := xs then return some (9, .power, more)
  for level in [1:6] do
    if let some (op, more) := Parser.operator? level xs then
      return some (8-level, .arithmetic op, more)
  match identifier xs with
  | ("AND", tail) => return some (2, .andBits, tail)
  | ("OR", tail) => return some (1, .orBits, tail)
  | _ => return none

def apply (op : Infix) (a b : Datum) : Action Datum := do
  match op, a, b with
  | .arithmetic .plus, .str x, .str y =>
    if x.length + y.length > 255 then throw (.message "String too long")
    return .str (x ++ y)
  | .arithmetic (.test rel), .str x, .str y =>
    return .num (.integer (if rel.holds (compare x y) then -1 else 0))
  | .arithmetic op, .num x, .num y => return .num (← liftEval (applyOp op x y))
  | .power, .num x, .num y => return .num (← liftEval (Power.eval x y))
  | .andBits, _, _ | .orBits, _, _ =>
    let x := (← a.integer).toInt16.toUInt16
    let y := (← b.integer).toInt16.toUInt16
    let z := match op with | .andBits => x &&& y | _ => x ||| y
    return .num (.integer z.toInt16)
  | _, _, _ => throw (.basic .typeMismatch)

/-- VAL ignores space, horizontal tab, and line feed within a number.
Vertical tab, form feed and carriage return end a decimal prefix. -/
def valBlank (c : Char) := c == ' ' || c == '\t' || c == '\n'

/-- VAL recognises a radix prefix only at the start of the number.
The sign accepted for a decimal is not part of a radix prefix. -/
def valRadix (source : List Char) : Action Value := do
  let (base, digits) := match source with
    | c :: tail =>
      if c.toUpper == 'H' then (16, tail)
      else if c.toUpper == 'O' then (8, tail)
      else (8, source)
    | [] => (8, [])
  let (n, _) := Parser.unsigned base 0 (digits.map fun c => .char c.toUpper)
  if n ≥ 65536 then throw (.basic .overflow)
  return .integer n.toInt16

def val (s : String) : Action Value := do
  let chars := s.toList.filter fun c => !valBlank c
  if let '&' :: source := chars then return ← valRadix source
  let (neg, digits) := match chars with
    | '-' :: t => (true, t)
    | '+' :: t => (false, t)
    | _ => (false, chars)
  let some c := digits.head? | return .integer 0
  unless c.isDigit || c == '.' do return .integer 0
  let ([.numeric v], _, warning) := Tokenizer.decimal false digits | return .integer 0
  if warning then
    write "Overflow\r\n"
    setColumn 0
  return if neg then v.negate else v

def unary (name : String) (v : Datum) : Action Datum := do
  match name with
  | "CHR$" => return .str (String.singleton (Char.ofNat (← v.natural 255)))
  | "ASC" =>
    let some c := (← v.string).toList.head? | throw (.basic .illegal)
    return .int c.toNat
  | "LEN" => return .int (← v.string).length
  | "STR$" => return .str ((← v.number).text.dropEnd 1).copy
  | "VAL" => return .num (← val (← v.string))
  | "INT" => return .num (← v.number).floor
  | "PEEK" => return .int ((← environment).peek (← v.integer).toInt16.toUInt16.toNat).toNat
  | _ => throw (.basic .syntaxError)

def repeatCharacter (count : Nat) (v : Datum) : Action Datum := do
  let ch ← match v with
    | .str s => do
      let some c := s.toList.head? | throw (.basic .illegal)
      pure c
    | .num _ => do pure (Char.ofNat (← v.natural 255))
  return .str (String.ofList (List.replicate count ch))

/-- A space ends a hexadecimal or octal operand. The first letter of an
operator such as AND belongs to the next word. -/
def basedDigits (base acc : Nat) : Code → Nat × Code
  | [] => (acc, [])
  | t :: ts => match Parser.digit base t with
    | some d => basedDigits base (acc * base + d) ts
    | none => (acc, spaces (t :: ts))

def based (base : Nat) (xs : Code) : Action (Datum × Code) := do
  let (value, rest) := basedDigits base 0 xs
  if value ≥ 65536 then throw (.basic .overflow)
  return (.num (.integer value.toInt16), rest)

def closing : Code → Action Code
  | .char ')' :: rest => pure (spaces rest)
  | _ => throw (.basic .syntaxError)

/- Each descent consumes a token, a prefix or a parenthesis, with
two extra calls per infix. The bound is local to the current source line. -/
mutual
def parse (w : Workspace) (limit : Nat) (minPrec : Nat)
    (xs : Code) : Action (Datum × Code) := do
  let n+1 := limit | throw (.basic .syntaxError)
  let (a, rest) ← primary w n (spaces xs)
  more w n minPrec a rest

def more (w : Workspace) (limit : Nat) (minPrec : Nat)
    (a : Datum) (xs : Code) : Action (Datum × Code) := do
  let n+1 := limit | throw (.basic .syntaxError)
  let some (prec, op, tail) := infix? xs | return (a, xs)
  if prec < minPrec then return (a, xs)
  let (b, rest) ← parse w n (prec+1) tail
  more w n minPrec (← apply op a b) rest

/-- Check each subscript before evaluating the next one. Additional
expressions may have effects, including polling the keyboard. -/
def indices (w : Workspace) (limit : Nat) (xs : Code) : Action (List Nat × Code) := do
  let n+1 := limit | throw (.basic .syntaxError)
  let (x, rest) ← parse w n 0 xs
  let i ← x.natural
  if let .char ',' :: more := rest then
    let (y, tail) ← parse w n 0 more
    return ([i, ← y.natural], ← closing tail)
  return ([i], ← closing rest)

/-- Only STRING$ and MID$ accept a comma. A unary call must close
before coercion and never evaluates a spurious second argument. -/
def call (w : Workspace) (limit : Nat) (name : String) (xs : Code) :
    Action (Datum × Code) := do
  let n+1 := limit | throw (.basic .syntaxError)
  let (first, rest) ← parse w n 0 xs
  match name with
  | "STRING$" =>
    let count ← first.natural 255
    let .char ',' :: more := rest | throw (.basic .syntaxError)
    let (v, tail) ← parse w n 0 more
    return (← repeatCharacter count v, ← closing tail)
  | "MID$" =>
    let .char ',' :: more := rest | throw (.basic .syntaxError)
    let text ← first.string
    let (i, tail) ← parse w n 0 more
    let start ← i.natural 255
    expect (start > 0) .illegal
    let (count, after) ← match tail with
      | .char ',' :: t => do
        let (v, endPos) ← parse w n 0 t
        pure (← v.natural 255, endPos)
      | _ => pure (255, tail)
    return (.str (((text.drop (start-1)).take count).copy), ← closing after)
  | _ =>
    let tail ← closing rest
    return (← unary name first, tail)

def primary (w : Workspace) (limit : Nat) (xs : Code) :
    Action (Datum × Code) := do
  let n+1 := limit | throw (.basic .syntaxError)
  match xs with
  | [] => throw (.basic .missing)
  | .hex :: t => based 16 t
  | .octal :: t => based 8 t
  | .char '"' :: t =>
    let text := t.takeWhile (· != .char '"')
    return (.str (expand text), spaces (t.drop (text.length+1)))
  | .char '-' :: t | .char '+' :: t =>
    let (a, rest) ← parse w n 8 t
    -- GW-BASIC accepts either unary sign on a string and leaves it unchanged.
    match a with
    | .str _ => return (a, rest)
    | .num v => return (.num (if xs.head? == some (.char '-') then v.negate else v), rest)
  | .char '(' :: t =>
    let (v, .char ')' :: rest) ← parse w n 0 t | throw (.basic .syntaxError)
    return (v, spaces rest)
  | .keyword k :: t =>
    let dest ← match k with
      | .cint => pure NumericType.integer
      | .csng => pure NumericType.single
      | .cdbl => pure NumericType.double
      | _ => throw (.basic .syntaxError)
    let .char '(' :: t := spaces t | throw (.basic .syntaxError)
    let (v, .char ')' :: rest) ← parse w n 0 t | throw (.basic .syntaxError)
    return (.num (← liftEval ((← v.number).coerceTo dest)), spaces rest)
  | _ =>
    if let .char c :: _ := xs then
      if c.isAlpha then
        let (word, suffix) := identifier xs
        if textKeywords.contains word then
          let (name, tail) ← match word with
            | "INKEY" | "MID" | "CHR" | "STRING" | "STR" => do
              let .char '$' :: tail := spaces suffix | throw (.basic .syntaxError)
              pure (word ++ "$", spaces tail)
            | "VAL" | "ASC" | "INT" | "PEEK" | "LEN" => pure (word, spaces suffix)
            | _ => throw (.basic .syntaxError)
          if name == "INKEY$" then
            match ← request .pollKey with
            | .idle => return (.str "", tail)
            | .closed => throw .closed
            | .byte b => return (.str (String.singleton (Char.ofNat b.toNat)), tail)
          let .char '(' :: t := tail | throw (.basic .syntaxError)
          return ← call w n name t
        let (s, tail) ← symbol xs
        let .char '(' :: t := tail | return (← fetch w s [], tail)
        let (ix, rest) ← indices w n t
        return (← fetch w s ix, rest)
    match Parser.primary xs with
    | .error d => throw (.basic d)
    | .ok (e, rest) => return (.num (← liftEval (e.eval w.vars)), rest)
end

def read (w : Workspace) (xs : Code) :=
  parse w (4 * xs.length + 4) 0 xs

def target (w : Workspace) (xs : Code) :
    Action (Symbol × List Nat × Code) := do
  let (s, rest) ← symbol xs
  let .char '(' :: tail := rest | return (s, [], rest)
  let (ix, after) ← indices w (4 * tail.length + 4) tail
  return (s, ix, after)

end GWBasic.Spec.Expression
