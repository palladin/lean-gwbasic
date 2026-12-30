import GWBasic.Proofs.Text.Expression.Builtin.Val.Buffer
import GWBasic.Proofs.Text.Output

/-! A successful parse returns to valDone. Radix overflow transfers to the normal BASIC error handler. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Val

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq compared_ge get_write)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At)
open Spec (Value)
open Interactive.Entry.Reader (chars char_code digit)
open Spec.Expression (valBlank)

variable {s t r : CPU.State} {pc dst : Int64} {gas cost need n j k p : Nat}
  {m u : MachineState} {rs : List XReg} {d e : MachineData} {i : Word}
  {v : Value} {x : String} {bs out tail : List UInt8} {b : UInt8} {neg : Bool}


open Entry.Scan.Extended.Decimal.Val (afterWarning)

theorem Protected.warn (h : Protected s t) (warn : Bool) :
    Protected (afterWarning s warn) (afterWarning t warn) := by
  cases warn with
  | false => exact h
  | true =>
    refine ⟨fun buf lo hi => h.low buf lo hi,fun buf lo hi => h.high buf lo hi,?_⟩
    intro r hr
    simp [afterWarning,get_put,h.reg r hr]

def message (warn : Bool) : List UInt8 := if warn then "Overflow\r\n".toUTF8.data.toList else []

def reply (neg warn : Bool) (v : Value) : Spec.Action Value := do
  if warn then
    Spec.Action.write "Overflow\r\n"
    Spec.Action.setColumn 0
  return if neg then v.negate else v

abbrev cycle (gas : Nat) (m : MachineState) := Console.cycle .terminal gas (.running none m)

inductive ParsedAt (n need gas : Nat) (s : CPU.State) (m : MachineState) (neg : Bool) (line : Word) :
    Spec.Action Value → Prop where
  | ok {g t u v warn} (le : need ≤ g) (mem : Protected (afterWarning s warn) t)
      (after : At n textpc%L.valDone t u)
      (upper : CPU.PreservesUpper m.data u.data) (val : Holds t v)
      (small : neg = true → v ≠ .integer (-32768))
      (eq : cycle gas m = output (message warn) (cycle g u)) : ParsedAt n need gas s m neg line (reply neg warn v)
  | error {g t u} (le : need ≤ g) (mem : Protected s t) (after : At n textpc%L.overflow t u)
      (upper : CPU.PreservesUpper m.data u.data)
      (number : t.get .X12 = line) (eq : cycle gas m = cycle g u) : ParsedAt n need gas s m neg line (throw (.basic .overflow))

theorem ParsedAt.prefixRun {line : Word} {act : Spec.Action Value}
    (h : ParsedAt n need j t u neg line act) (mem : Protected s t) (k : CPU.PreservesUpper m.data u.data)
    (eq : cycle gas m = cycle j u) : ParsedAt n need gas s m neg line act := by
  cases h with
  | ok le kept after upper val small run =>
    exact .ok le ((mem.warn _).trans kept) after (k.trans upper) val small (eq.trans run)
  | error le kept after upper number run =>
    exact .error le (mem.trans kept) after (k.trans upper) number (eq.trans run)

abbrev Parsed (n need gas : Nat) (s : CPU.State) (m : MachineState) (neg : Bool)
    (act : Spec.Action Value) := ParsedAt n need gas s m neg (s.get .X12) act

theorem Parsed.pre {act : Spec.Action Value}
    (h : Parsed n need j t u neg act) (mem : Memory s t) (k : CPU.PreservesUpper m.data u.data)
    (eq : cycle gas m = cycle j u) : Parsed n need gas s m neg act := by
  unfold Parsed
  rw [←mem.line]
  exact h.prefixRun mem.toProtected k eq

def decimal (neg : Bool) (bs : List UInt8) : Spec.Action Value := do
  let some c := (chars bs).head? | return .integer 0
  unless c.isDigit || c == '.' do return .integer 0
  let ([.numeric v], _, warning) := Spec.Tokenizer.decimal false (chars bs) | return .integer 0
  if warning then
    Spec.Action.write "Overflow\r\n"
    Spec.Action.setColumn 0
  return if neg then v.negate else v

end GWBasic.Proofs.Text.Expression.Builtin.Val
