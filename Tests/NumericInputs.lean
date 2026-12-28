/-! Additional inputs for the live PC-BASIC comparison. The reference
supplies every expected byte independently of both interpreters. -/

namespace GWBasic.Tests.NumericInputs

private def exponents : List String :=
  let powers := [-45, -39, -38, -30, -16, -10, -8, -7, -5, -3, -1, 0,
    1, 5, 7, 9, 16, 24, 30, 36, 37, 38, 39, 45]
  let coefficients := ["1", "2.5", "9.999999", "1.234567890123456",
    "1.7014118", "2.9387359", "16777217", "3.14159265"]
  powers.flatMap fun p => coefficients.flatMap fun c =>
    [s!"?{c}E{p}", s!"?{c}D{p}"]

private def conversions : List String :=
  let limits := [
    "-32768", "-32768.4", "-32768.5", "-0.5", "-0", "0", ".01", "0.1",
    "1.5", "-2.5", "32766.5", "32767.4", "32767.5", "32768", "65535",
    "65536", "8388609", "16777215", "16777216", "16777217", "16777218",
    "16777219", "16777220", "12345678901234567", "18446744073709551616",
    "12345678901234567890123456789012345678", "170141183460469231731687303715884105728",
    "9.999999999999999", "0.4999999999999999", "1.0000000596046448",
    "1.0000001788139343", "1.234567890123456789", "-1.000000000000001"]
  limits.flatMap fun v =>
    [s!"?{v}", s!"?{v}!", s!"?{v}#", s!"?CINT({v}#)", s!"?CDBL(CSNG({v}#))", s!"?CDBL({v}!)"]

private def syntaxAndRange := [
  "?1E- 2", "?1E2%", "?1D1!", "?1E+1#", "?1.2%", "?1.12345678E-2",
  "CLS 32768", "CLS -32769", "CLS 1E20", "CLS -0.5", "?CINT(32767.5)",
  "?1D", "?1E", "?CINT(-32768)", "?-&H8000", "?CDBL(-&H8000)", "?CINT(-&H8000)",
  "?+(-(-(-1.25#)))", "?1E999", "?1D-900", "?0D1000", "?-.000000000001!"]

private def additions := [
  "?40+2;10-3-2;10-(3-2);10--3;--4+-2", "?1 + - ( 2 - 3 )", "?-(4+3)-(-1+2)",
  "?32767+1;32767+32767;&H8000-1;0-&H8000;&H8000-&H8000",
  "?1.5+2.25;1.25#-2!;CINT(1.5+2.25);CDBL(1+2-3)",
  "?16777217#-16777216!;16777216!+1-16777216!;16777216!+3-16777216!",
  "?1E38+1E38;1D38+1D38", "?-1E38-1E38;-1D38-1D38",
  "?CINT(32767+1)", "?1+", "?1--", "?1+2-", "?(1+2", "?1+(2-3)", "?1+2:?-3-4",
  "A%=40:A%=A%+2:?A%", "A#=1D20:A#=A#+3D20:?A#-A#",
  "A%=32767:A%=A%+1", "?A%", "?1E-38-9E-39", "?1D-38-9D-39"]

private def pairs : List String :=
  let values := ["0", "1", "&H8000", "-2", "1.25!", "1.25#", "1E-30", "1D-30",
    "1E30", "1D30", "16777216!", "1234567890123456#"]
  values.flatMap fun a => values.map fun b => s!"?{a}+{b};{a}-{b}"

def suites : List (String × List String) := [
  ("addition and subtraction", additions),
  ("pairs of numeric types", pairs),
  ("syntax and range", syntaxAndRange),
  ("decimal exponents", exponents),
  ("conversion boundaries", conversions)]

end GWBasic.Tests.NumericInputs
