import GWBasic.Proofs.Text.Shared
import GWBasic.Proofs.Interactive.Tests

/-! Resolve all statement choices against the loaded quotation. Each
pair of compare and branch instructions is checked in the kernel. -/

namespace GWBasic.Proofs.Text.Statement

open Core AArch64 Interactive
open Interactive.Entry
open Kraken.AArch64 (MachineState)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

verify_text L.dispatchToken .. L.dispatchToken_456

def region : Block.Region where
  cut pc := pc < textpc%L.dispatchToken || pc > textpc%L.dispatchToken_456

noncomputable def exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

open Lean Elab Term in
elab "dispatchChoices%" : term => do
  let ks := Interpreter.keywords ++ Interpreter.textKeywords
  let table ← ks.mapM fun k => do
    let some pc := ImageIndex.code.labels.label? k.entry
      | throwError "missing statement target {k.entry}"
    return (k.token.toNat, pc)
  return toExpr table

def choices : List Test.Case :=
  (dispatchChoices% : List (Nat × Int64)).map (fun (b,pc) => ⟨.eq,.ofNat 64 b,pc⟩) ++
    [⟨.lt,65,textpc%L.syntax⟩,⟨.lt,91,textpc%L.assign⟩]

open Lean Elab Tactic in
elab "text_chain " lo:ident " to " hi:ident : tactic => do
  let start ← ofExcept (Block.address lo)
  let stop ← ofExcept (Block.address hi)
  unless start ≤ stop && (stop - start) % 8 == 0 do
    throwError "expected a range of CMP/branch pairs"
  for addr in [start : stop : 8] do
    let a := mkIdent s!"textAt{addr}".toName
    let b := mkIdent s!"textAt{addr+4}".toName
    let next := Syntax.mkNumLit (toString (addr+8))
    let step := mkIdent `more
    evalTactic (← `(tactic| (
      refine Test.Checks.cons (next := $next) ?_ ?_
      · intro gas s
        rw [$step ($a _), $step ($b _)]
        rfl)))
  evalTactic (← `(tactic| exact .nil))

theorem branches : Test.Checks exec .X1 textpc%L.dispatchToken_456 textpc%L.dispatchToken choices := by
  text_chain L.dispatchToken to L.dispatchToken_456

inductive Handler where
  | print | goTo | run | list | new | edit | cls | finish | endLine | stop | data
  | letVar | system | forLoop | nextLoop | input | branch | goSub | returnSub
  | key | screen | segment | poke | doubles | dim | lineInput | fileError
  | assignment | syntaxError
  deriving DecidableEq, Repr

def Handler.pc : Handler → Int64
  | .print => textpc%L.print
  | .goTo => textpc%L.goto
  | .run => textpc%L.run
  | .list => textpc%L.list
  | .new => textpc%L.new
  | .edit => textpc%L.editCmd
  | .cls => textpc%L.cls
  | .finish => textpc%L.end
  | .endLine => textpc%L.endLine
  | .stop => textpc%L.stop
  | .data => textpc%L.data
  | .letVar => textpc%L.let
  | .system => textpc%L.system
  | .forLoop => textpc%L.forLoop
  | .nextLoop => textpc%L.nextLoop
  | .input => textpc%L.inputCmd
  | .branch => textpc%L.ifCmd
  | .goSub => textpc%L.goSub
  | .returnSub => textpc%L.returnSub
  | .key => textpc%L.keyCommand
  | .screen => textpc%L.screenCommand
  | .segment => textpc%L.defCommand
  | .poke => textpc%L.pokeCommand
  | .doubles => textpc%L.defineDouble
  | .dim => textpc%L.dimension
  | .lineInput => textpc%L.lineCommand
  | .fileError => textpc%L.fileError
  | .assignment => textpc%L.assign
  | .syntaxError => textpc%L.syntax

def route (b : UInt8) : Handler :=
  match b.toNat with
  | 145 => .print
  | 137 => .goTo
  | 138 => .run
  | 147 => .list
  | 148 => .new
  | 166 => .edit
  | 192 => .cls
  | 129 => .finish
  | 143 | 161 => .endLine
  | 144 => .stop
  | 132 => .data
  | 136 => .letVar
  | 254 => .system
  | 130 => .forLoop
  | 131 => .nextLoop
  | 133 => .input
  | 139 => .branch
  | 141 => .goSub
  | 142 => .returnSub
  | 150 => .key
  | 153 | 154 | 155 | 156 => .screen
  | 157 => .segment
  | 159 => .poke
  | 160 => .doubles
  | 162 => .dim
  | 163 => .lineInput
  | 164 => .fileError
  | n => if 65 ≤ n ∧ n < 91 then .assignment else .syntaxError

theorem outside (h : Handler) : region.cut h.pc = true := by cases h <;> decide +kernel

def target (b : UInt8) := Test.select textpc%L.dispatchToken_456 (CPU.widen b) choices

theorem table : ∀ b : UInt8, target b = (route b).pc ∨
    target b = textpc%L.dispatchToken_456 ∧ route b = .syntaxError := by decide +kernel

theorem select {s : CPU.State} {m : MachineState} {b : UInt8}
    (rep : Block.Represents (located textpc%L.dispatchToken s) m)
    (first : s.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [] ∧ Block.Represents (located (route b).pc t) u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+115) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨g,t,lo,fr,path⟩ := branches.runSegment s (gas+1)
  rw [first] at path
  change exec (gas+115) textpc%L.dispatchToken s = exec g (target b) t at path
  have reached : ∃ k, gas ≤ k ∧ exec (gas+115) textpc%L.dispatchToken s = exec k (route b).pc t := by
    rcases table b with hit | ⟨miss,err⟩
    · rw [hit] at path
      exact ⟨g,by omega,path⟩
    · obtain ⟨k,rfl⟩ := Interactive.Entry.splitGas g 1
      rw [miss, more (textstep%L.dispatchToken_456 _)] at path
      rw [err]
      exact ⟨k,by omega,path⟩
  obtain ⟨k,ge,run⟩ := reached
  unfold exec at run
  rw [Block.exit (outside _)] at run
  obtain ⟨u,actual,kept,_,eq⟩ := Block.reaches rep run
  exact ⟨k,t,u,ge,fr,actual,kept,eq⟩

end GWBasic.Proofs.Text.Statement
