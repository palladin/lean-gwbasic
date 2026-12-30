namespace GWBasic.Tests.Mortgage

/-! Run the original program supplied by the caller. The comparison grid
and schedule values below were checked independently with PC-BASIC.
The program file is never edited or bundled with the interpreter. -/

private def payments : List String := [
  "599.55 611.54 623.53 635.52",
  "615.72 628.03 640.34 652.66",
  "632.07 644.71 657.35 669.99",
  "648.60 661.57 674.54 687.51",
  "665.30 678.61 691.91 705.22",
  "682.18 695.82 709.46 723.11",
  "699.21 713.20 727.18 741.17",
  "716.41 730.74 745.07 759.40",
  "733.76 748.44 763.12 777.79",
  "751.27 766.29 781.32 796.34",
  "768.91 784.29 799.67 815.05",
  "786.70 802.43 818.17 833.90",
  "804.62 820.71 836.81 852.90",
  "822.68 839.13 855.58 872.04",
  "840.85 857.67 874.49 891.31"]

private def checkPayments (screen : String) : IO Unit := do
  for (row, y) in payments.zipIdx 6 do
    for (amount, x) in (row.splitOn " ").zipIdx do
      let col := 9 + x * 8
      unless screen.contains s!"\x1b[{y};{col}H {amount}" do
        throw <| IO.userError s!"Missing payment {amount} at row {y}, column {col}"

private def checkSchedule (screen : String) : IO Unit := do
  for field in [
      "MONTHLY PAYMENTS ARE ====> 599.55 ",
      "  1       99.55     500.00   99900.45",
      " 12      105.16     494.39   98772.01",
      "INTEREST FOR 12 PERIODS =  5966.60 ",
      "359      593.60       5.95     597.01",
      "360      596.56       2.99       0.45",
      "INTEREST FOR 12 PERIODS =     8.94 "] do
    unless screen.contains field do throw <| IO.userError s!"Missing schedule field {repr field}"

/-- Exercise the two menus, invalid inputs, the last partial year and
a return to the main menu. The leading space dismisses the title screen. -/
def compare (exe : System.FilePath) (native : Option System.FilePath) (file : String) : IO Unit := do
  let run := fun (cmd : System.FilePath) (flags : Array String) (input : String) => do
    let r ← IO.Process.output {cmd := cmd.toString, args := flags ++ #["--steps", "20000", file]} (some input)
    if r.exitCode != 0 || !r.stderr.isEmpty then
      throw <| IO.userError s!"{cmd} could not run {file} {r.stderr}"
    return r.stdout
  let session := fun (input : String) (check : String → IO Unit) => do
    let expected ← run exe #[] input
    check expected
    unless (← run exe #["--kraken"] input) == expected do
      throw <| IO.userError "Kraken and Lean produced different screens"
    if let some bin := native then
      unless (← run bin #[] input) == expected do
        throw <| IO.userError "Native and Lean produced different screens"
  session " 1100000\n6\n30\n \x1b" checkPayments
  session " 2100000\n36\n6\n40\n30\n361\n1\n 359\n 0\n\x1b" checkSchedule
  IO.println "Both mortgage menus passed, including 60 payments and the first and final schedule pages."

end GWBasic.Tests.Mortgage
