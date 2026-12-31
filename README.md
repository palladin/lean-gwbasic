# GW-BASIC in Lean

[![CI](https://github.com/palladin/lean-gwbasic/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/palladin/lean-gwbasic/actions/workflows/ci.yml)

This project implements an interactive, text-mode subset of **GW-BASIC 3.23
for DOS**. Both the [executable Lean specification](GWBasic/Spec) and the
[AArch64 interpreter](GWBasic/AArch64/Interpreter/TextMode.lean) written
with [Kraken](https://github.com/AeneasVerif/kraken) read BASIC at runtime.

![Native GW-BASIC prompt showing LIST 940 and lines 2690–2780 of MORTGAGE.BAS, with the four function keys below](docs/images/mortgage-listing.png)

*The native interpreter shows the loop that prints a year of payments.
[List and run IBM’s MORTGAGE.BAS](docs/mortgage.md).*

## Try it

With [Lean 4.37.1](lean-toolchain) and Lake, start the interpreter from the project root.

```sh
lake exe gwbasic
```

At the `Ok` prompt, enter these lines to list a program and print the first five squares.

```basic
10 FOR I = 1 TO 5
20 PRINT I; I * I
30 NEXT I
LIST
RUN
```

Type `SYSTEM` to exit. You can also run a file with
`lake exe gwbasic examples/hello.bas`.

| To run the AArch64 interpreter | Command |
| --- | --- |
| Through Kraken’s instruction semantics | `lake exe gwbasic --kraken` |
| Natively on Apple Silicon with macOS Command Line Tools | `lake exe native` then `./bin/gwbasic` |

## What Lean proves

The [`interpreter_correct` theorem](GWBasic/Proofs/Text/Simulation.lean#L219)
proves that the Lean specification and the assembly running under Kraken
produce the same sequence of observable events from startup, for every
possible keyboard, interrupt, poll and file reply. This includes sessions
that run forever. The native executable and OS handlers are tested separately.

## Documentation

- [Using the prompt, files and function keys](docs/guide.md) · [BASIC examples](docs/examples.md)
- [GW-BASIC compatibility and limitations](docs/GW-BASIC.md)
- [Interpreter architecture](docs/architecture.md) · [Agreement proof](docs/proof.md)
- [Verification, tests and benchmarks](docs/verification.md)

[MIT License](LICENSE)
