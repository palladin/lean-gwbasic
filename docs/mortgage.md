# List and run IBM’s MORTGAGE.BAS

IBM’s [mortgage calculator](https://github.com/microsoft/MS-DOS/blob/main/v1.25/bin/MORTGAGE.BAS)
compares monthly payments and prints an amortization schedule. The copy
in Microsoft’s MS-DOS archive is an unprotected, tokenized BASIC file.
From the project root, download a copy into `.lake/samples`.

```sh
mkdir -p .lake/samples
curl -fL https://raw.githubusercontent.com/microsoft/MS-DOS/main/v1.25/bin/MORTGAGE.BAS -o .lake/samples/MORTGAGE.BAS
```

## Reproduce the listing

The command line can run the original file directly. The interactive
`LOAD` command reads numbered text. Use the project’s [Lean reader](../GWBasic/Spec/Disk.lean)
to put a text copy in a separate directory and start the interpreter there.
Use an 80-column terminal with at least 25 rows.

```sh
lake build gwbasic
lake env lean --stdin <<'LEAN'
import GWBasic.Spec.Disk

#eval show IO Unit from do
  let bytes ← IO.FS.readBinFile ".lake/samples/MORTGAGE.BAS"
  let listing ← IO.ofExcept (GWBasic.Spec.Disk.read bytes)
  IO.FS.createDirAll ".lake/samples/text"
  IO.FS.writeFile ".lake/samples/text/MORTGAGE.BAS" listing
LEAN
(cd .lake/samples/text && ../../build/bin/gwbasic)
```

The README shows a recording of the [native interpreter](guide.md#native-interpreter-on-apple-silicon)
rendered in a DOS font. To use that interpreter on Apple Silicon, build it
with `lake exe native` and replace the last command above with
`(cd .lake/samples/text && ../../../bin/gwbasic)`.

At the `Ok` prompt, load the program, show its title and list the loop
that prints twelve payments. `COLOR 11` selects bright cyan.

```basic
LOAD "MORTGAGE.BAS"
LIST 940
COLOR 11:LIST 2690-2780
```

Line 2710 starts at payment `PD`. Line 2711 stops the loop from printing
past the final payment. Lines 2720–2740 accumulate interest and print each
row. Lines 2770–2780 print the interest total for that page.

Type `RUN` to start the calculator or `LIST` to see the entire listing.

## Run the original file

To skip the prompt, choose either command below. The program needs at
least 40 columns and 25 rows.

```sh
lake exe gwbasic .lake/samples/MORTGAGE.BAS
lake exe gwbasic --kraken .lake/samples/MORTGAGE.BAS
```

On Apple Silicon, you can also run the original program natively.

```sh
lake exe native
./bin/gwbasic .lake/samples/MORTGAGE.BAS
```

## Try the amortization schedule

Press **Space** at the title. Choose **1** to compare payments or **2**
for an amortization schedule. The menu takes one key immediately. Use
**Enter** after each number. For option 2 try `100000`, `6`, `30` and
starting payment `1`. The monthly payment is `599.55` and interest for the
first 12 payments is `5966.60`. Press **Space** for another period, enter
`0` to return to the menu or press **Esc** at the results screen to leave.

The program runs standalone. Its optional return to the IBM `SAMPLES`
launcher via `CHAIN` requires disk commands outside this subset.

## Check the results

[The mortgage regression](../Tests/Mortgage.lean) checks all 60 comparison
cells and the first and last pages of the schedule. It runs the supplied
file through the CLI and compares complete output, including cursor moves.

```sh
lake exe compare_pcbasic --native ./bin/gwbasic --mortgage .lake/samples/MORTGAGE.BAS
printf ' 2100000\n6\n30\n1\n\033' | lake exe verify --input - .lake/samples/MORTGAGE.BAS
```

[Back to the README](../README.md)
