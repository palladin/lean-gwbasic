import GWBasic.Spec.Source

/-! Numeric literals are unsigned during tokenization. A preceding sign
is a separate operator. Line references stay available to the line reader. -/

namespace GWBasic.Spec.Tokenizer

/-- Extract a decimal digit sequence, preserving trailing spaces for LIST. -/
def digits : List Char → List Char × List Char
  | [] => ([], [])
  | c :: tail =>
    if c.isDigit then
      let (ds, rest) := digits tail
      (c :: ds, rest)
    else if c == ' ' then
      let (ds, rest) := digits tail
      if ds.isEmpty then ([], c :: tail) else (ds, rest)
    else ([], c :: tail)

def coefficient (xs : List Char) : Nat :=
  xs.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

def exponent (rest : List Char) : Int × List Char :=
  let (negative, xs) := match rest with
    | '-' :: tail => (true, tail)
    | '+' :: tail => (false, tail)
    | _ => (false, rest)
  let (ds, tail) := digits xs
  let power := (coefficient ds : Int)
  let after := match tail.dropWhile (· == ' ') with
    | '%' :: more => more
    | _ => tail
  (if negative then -power else power, after)

structure Suffix where
  power : Int := 0
  exp : Bool := false
  force : Option MBF.Precision := none

def suffix (rest : List Char) : Suffix × List Char :=
  match rest.dropWhile (· == ' ') with
  | '%' :: xs => ({}, xs)
  | '!' :: xs => ({ force := some .single }, xs)
  | '#' :: xs => ({ force := some .double }, xs)
  | c :: xs =>
    let marker := c.toUpper
    if marker == 'E' && xs.head?.any (fun ch => ['L', 'Q'].contains ch.toUpper) then ({}, rest)
    else if marker == 'E' || marker == 'D' then
      let (power, tail) := exponent xs
      ({ power, exp := true, force := if marker == 'D' then some .double else none }, tail)
    else ({}, rest)
  | [] => ({}, rest)

/-- A percent after a literal terminates the digits. Only ! and # force
precision. Fractional trailing zeroes do not count toward the eight-digit cutoff. -/
def decimal (target : Bool) (source : List Char) : Code × List Char × Bool := Id.run do
  let (whole, rest) := digits source
  if target && !whole.isEmpty then
    return ((toString (coefficient whole)).toList.map Token.char, rest, false)
  let (point, fraction, tail) := match rest.dropWhile (· == ' ') with
    | '.' :: xs => (true, digits xs)
    | _ => (false, [], rest)
  let (ending, after) := suffix tail
  let n := coefficient (whole ++ fraction)
  if !point && !ending.exp && ending.force.isNone && n < 32768 then
    return ([.numeric (.integer n.toInt16)], after, false)
  let significant := (fraction.reverse.dropWhile (· == '0')).reverse
  let count := ((whole ++ significant).dropWhile (· == '0')).length
  let precision := ending.force.getD (if count > 7 then .double else .single)
  let (value, warning) := MBF.decimal precision n (ending.power - fraction.length)
  return ([.numeric value], after, warning)

end GWBasic.Spec.Tokenizer
