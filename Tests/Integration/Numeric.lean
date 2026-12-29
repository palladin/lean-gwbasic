import GWBasic.AArch64.Runner
import GWBasic.Proofs.Interactive.Storage

namespace GWBasic.Tests.Numeric

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (MachineState)

/-- Stop at the next keyboard prompt and inspect the real CPU memory.
A failed command may still print a diagnostic before returning there. -/
private def atPrompt : Cycle State → Option MachineState
  | .pure (.next (.input _ work)) => some work
  | .impure (.writeByte _) k => atPrompt (k ())
  | _ => none

private def submit (work : MachineState) (line : String) : Option MachineState :=
  atPrompt (execute none (Machine.submit work line.toUTF8.data.toList))

/-- The minimum single is exactly 2^(-128). Promote that exact value
for the double test since its printed decimal loses the last bits. -/
private def minimumQuotient : Option Bool := do
  let a ← submit Machine.initial "A!=2.938736E-39/1"
  let b ← submit a "A#=A!/1#"
  guard ((← Mem.loadBytes b.data.dmem 564 4) == [0, 0, 0, 1])
  guard ((← Mem.loadBytes b.data.dmem 668 8) == [0, 0, 0, 0, 0, 0, 0, 1])
  let c ← submit b "A!=A!/2"
  let d ← submit c "A#=A#/2"
  guard ((← Mem.loadBytes d.data.dmem 564 4).all (· == 0))
  return (← Mem.loadBytes d.data.dmem 668 8).all (· == 0)

#guard minimumQuotient == some true

private def packed : Option Bool := do
  let a ← submit Machine.initial "A%=-2.5"
  let b ← submit a "A!=.1"
  let c ← submit b "A#=16777217"
  let d ← submit c "A%=32768"
  -- The overflowing assignment did not change A%. The three banks are
  -- adjacent and all numbers are little endian.
  guard ((← Mem.loadBytes d.data.dmem 512 2) == [0xfd, 0xff])
  guard ((← Mem.loadBytes d.data.dmem 564 4) == [0xcd, 0xcc, 0x4c, 0x7d])
  guard ((← Mem.loadBytes d.data.dmem 668 8) == [0, 0, 0, 0x80, 0, 0, 0, 0x99])
  let e ← submit d "A=-1.5"
  guard ((← Mem.loadBytes e.data.dmem 564 4) == [0, 0, 0xc0, 0x81])
  let f ← submit e "Z#=-.1#"
  guard ((← Mem.loadBytes f.data.dmem 868 8) == [0xcd, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0x7d])
  -- Read the previous values from their banks and store the results
  -- of addition, promotion and double-precision cancellation.
  let g ← submit f "A%=A%+45"
  let h ← submit g "A!=A%+.5"
  let i ← submit h "A#=A#-16777216!"
  let j ← submit i "A%=32767+1"
  guard ((← Mem.loadBytes j.data.dmem 512 2) == [42, 0])
  guard ((← Mem.loadBytes j.data.dmem 564 4) == [0, 0, 0x2a, 0x86])
  guard ((← Mem.loadBytes j.data.dmem 668 8) == [0, 0, 0, 0, 0, 0, 0, 0x81])
  -- Check a negative signed product, a single with guard digit 9 and
  -- a double whose least significant byte changes on multiplication.
  let k ← submit j "A%=A%*-2"
  let l ← submit k "A!=16385*8201"
  let m ← submit l "A#=16777217#*16777217#"
  guard ((← Mem.loadBytes m.data.dmem 512 2) == [0xac, 0xff])
  guard ((← Mem.loadBytes m.data.dmem 564 4) == [0, 0x26, 0, 0x9c])
  guard ((← Mem.loadBytes m.data.dmem 668 8) == [0x80, 0, 0, 0, 1, 0, 0, 0xb1])
  let cleared ← submit m "RUN"
  return (← Mem.loadBytes cleared.data.dmem 512 364).all (· == 0)

#guard packed == some true

/-- Check the exact representation used by the prompt invariant.
Two different token streams can expand to the same LIST text. -/
private def storedLine (text : String) : Option Bool := do
  let input := text.toUTF8.data.toList
  let .pure (.next (.input _ work)) := Spec.Session.execute (Spec.submit {} input) | none
  let [row] := work.lines | none
  let expected := Proofs.Interactive.record row
  let machine ← submit Machine.initial text
  guard (machine.data.regs.X11.toNat == 1024 + expected.length)
  return (← Mem.loadBytes machine.data.dmem 1024 expected.length) == expected

#guard ["10 RUN A 1%23456", "20 LIST ? 99999%", "30 RUN PRINT 1.50",
        "40 ?0;28;29;31;34;58;256", "50 ?32767%0", "60 ?2.5!;1.265625#",
        "70 A%=A%+2:?10-(3-2);A#-16777216!", "80 ?1+2*3;(1+2)*3"].all
  fun text => storedLine text == some true

/-- Compare the token bytes of an entire listing, including line
references, numeric payloads and the implicit colon before ELSE. -/
private def storedListing (listing : String) : Option Bool := do
  let mut machine := Machine.initial
  let mut expected := []
  for row in listing.splitOn "\n" do
    if row.isEmpty then continue
    let .edit line := Spec.parseInput row.toUTF8.data.toList | none
    expected := expected ++ Proofs.Interactive.record line
    machine ← submit machine row
  guard (machine.data.regs.X11.toNat == 1024 + expected.length)
  return (← Mem.loadBytes machine.data.dmem 1024 expected.length) == expected

#guard storedListing (include_str "../../examples/factors.bas") == some true
#guard storedListing "10 IF X<2 THEN 50 ELSE IF Y THEN 60 ELSE PRINT 1.5#" == some true

end GWBasic.Tests.Numeric
