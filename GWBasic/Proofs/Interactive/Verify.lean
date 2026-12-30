import Lean.Elab.Command
import GWBasic.Proofs.Interactive.Steps

/-! Generate single-instruction lemmas for symbolic execution from
the linked quotation. Each result is checked against fetch. Branches
require a separate proof for the destination in the loader's labels. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.AArch64 Machine
open Kraken.AArch64 (Instr XReg)
open Lean Elab Command

namespace Verify

private abbrev Term := TSyntax `term
private abbrev M := CommandElabM

private def num (v : Nat) : Term := Syntax.mkNumLit (toString v)

private def register (r : XReg) : Term :=
  mkIdent (reprStr r).toName

/-- The selected image supplies candidate addresses. The three
declarations are its single-step semantics, fetch lemma and label lemma.
All generated proofs are checked against these declarations. -/
structure Target where
  image : Machine.Image
  stepName : Name
  fetchName : Name
  labelName : Name
  sizeName : Name

def numeric : Target := ⟨program, ``atInstruction, ``fetch, ``target, ``codeSize⟩

private def label (g : Target) (name : String) : M Term := do
  let some dst := g.image.labels.label? name | throwError "Unknown label {name}"
  return num dst.toInt.toNat

def step (g : Target) (id : Ident) (addr : Nat) (ins : Instr) : M Unit := do
  let atIns := mkIdent g.stepName
  let fetchAt := mkIdent g.fetchName
  let labelAt := mkIdent g.labelName
  let size := mkIdent g.sizeName
  let pc := num addr
  let i := num (addr / 4)
  let next := num (addr + 4)
  let s := mkIdent `s
  let emit (dst state proof : Term) : M Unit := do
    let e ← match observe .terminal g.image (.ofNat addr) 0 with
      | .pollKey => `(Event.pollKey)
      | .internal => `(Event.internal)
      | .accept => `(Event.accept)
      | .clear => `(Event.clear)
      | .tick => `(Event.tick)
      | .write _ => `(Event.write (CPU.byte (($s).get .X0)))
      | .edit => `(Event.edit)
      | .close => `(Event.close)
      | .notice _ => throwError "Unexpected notice in terminal mode"
    elabCommand (← `(theorem $id ($s : CPU.State) :
        $atIns $pc $s = .ok ($e, located $dst $state) := by
      rw [$fetchAt $pc (by decide)]
      exact $proof))
  let applyOp (state : Term) : M Unit := do emit next state (← `(rfl))
  let put (r : XReg) (value : Term) : M Unit := do
    applyOp (← `(CPU.State.put $s $(register r) $value))
  let get (r : XReg) : M Term := `(CPU.State.get $s $(register r))
  let imm (k : Int64) := num k.toInt.toNat
  let cmp (a : XReg) (b : Term) : M Unit := do
    applyOp (← `(compared $s $(register a) $b))
  let shifted (r : XReg) (k : Int64) : M Term := do `($(← get r) <<< ($(imm k) : Nat))
  let testZero (r : XReg) (name : String) (nz : Bool) : M Unit := do
    let dst ← label g name
    let test ← if nz then `($(← get r) != 0) else `($(← get r) == 0)
    emit (← `(if $test then $dst else $next)) s
      (← `(zeroBranch { $s with pc := $pc } (n := $size) (i := $i)
        $(register r) $(quote nz) ($labelAt $(quote name) $dst (by decide +kernel)) (by decide)))
  match ins with
  | ⟨.W64, .B (.label name)⟩ =>
    let dst ← label g name
    emit dst s (← `(jump { $s with pc := $pc } (n := $size) (i := $i)
      ($labelAt $(quote name) $dst (by decide +kernel)) (by decide)))
  | ⟨.W64, .BL (.label name)⟩ =>
    let dst ← label g name
    emit dst (← `(CPU.State.put $s .X30 $next))
      (← `(call { $s with pc := $pc } (n := $size) (i := $i)
        ($labelAt $(quote name) $dst (by decide +kernel)) (by decide)))
  | ⟨.W64, .CBZ (reg r) (.label name)⟩ => testZero r name false
  | ⟨.W64, .CBNZ (reg r) (.label name)⟩ => testZero r name true
  | ⟨.W64, .B_cond cc (.label name)⟩ =>
    let dst ← label g name
    let (test, proof, flag) ← match cc with
      | .EQ => pure (← `((·.equal)), ← `(fun h => h.equal), ← `(($s).equal))
      | .NE => pure (← `((!·.equal)), ← `(fun h => congrArg (!·) h.equal), ← `(!($s).equal))
      | .CS => pure (← `((·.ge)), ← `(fun h => h.ge), ← `(($s).ge))
      | .CC => pure (← `((!·.ge)), ← `(fun h => congrArg (!·) h.ge), ← `(!($s).ge))
      | .LS => pure (← `((fun s => !s.ge || s.equal)), ← `(CPU.lowerSame), ← `(!($s).ge || ($s).equal))
      | .HI => pure (← `((fun s => s.ge && !s.equal)), ← `(CPU.higher), ← `(($s).ge && !($s).equal))
      | .LT => pure (← `((·.signedLT)), ← `(fun h => h.signedLT), ← `(($s).signedLT))
      | .GE => pure (← `((!·.signedLT)), ← `(CPU.signedGE), ← `(!($s).signedLT))
      | _ => throwError "Unsupported condition"
    let cond := mkIdent (reprStr cc).toName
    emit (← `(if $flag then $dst else $next)) s
      (← `(conditional { $s with pc := $pc } (n := $size) (i := $i)
        $cond $test $proof (name := $(quote name)) rfl
        ($labelAt $(quote name) $dst (by decide +kernel)) (by decide)))
  | ⟨.W64, .RET (reg r)⟩ =>
    emit (← `(CPU.returnPC $s $(register r))) s (← `(rfl))
  | ⟨.W64, .MOVZ (reg r) (.int64 k) shift⟩ => put r (num (k.toInt.toNat <<< shift.toNat))
  | ⟨.W64, .UBFM (reg r) (reg a) l h⟩ =>
    if h == 63 then put r (← `($(← get a) >>> ($(num l) : Nat)))
    else if h+1 == l then put r (← `($(← get a) <<< ($(num (64-l)) : Nat)))
    else throwError "Unsupported bitfield at {addr}"
  | ⟨.W64, .SBFM (reg r) (reg a) 1 63⟩ => put r (← `(BitVec.sshiftRight $(← get a) 1))
  | ⟨.W64, .LSRV (reg r) (reg a) (reg b)⟩ =>
    put r (← `($(← get a) >>> (($(← get b)).toNat % 64)))
  | ⟨.W64, .LSLV (reg r) (reg a) (reg b)⟩ =>
    put r (← `($(← get a) <<< (($(← get b)).toNat % 64)))
  | ⟨.W64, .ANDS_i zr (reg a) (.int64 k)⟩ =>
    applyOp (← `(CPU.tested $s $(register a) $(imm k)))
  | ⟨.W64, .AND_i (base r) (reg a) (.int64 k)⟩ =>
    put r (← `($(← get a) &&& $(imm k)))
  | ⟨.W64, .ORR_i (base r) (reg a) (.int64 k)⟩ =>
    put r (← `($(← get a) ||| $(imm k)))
  | ⟨.W64, .EOR_i (base r) (reg a) (.int64 k)⟩ =>
    put r (← `($(← get a) ^^^ $(imm k)))
  | ⟨.W32, .ORR_s (reg r) (.low .XZR _) ⟨reg a, 0, .LSL⟩⟩ =>
    put r (← `((($(← get a)).take 32).zeroExtend 64))
  | ⟨.W64, .ORR_s (reg r) zr ⟨reg a, _, .LSL⟩⟩ => put r (← get a)
  | ⟨.W64, .ORR_s (reg r) (reg a) ⟨reg b, k, .LSL⟩⟩ =>
    put r (← `($(← get a) ||| $(← shifted b k)))
  | ⟨.W64, .AND_s (reg r) (reg a) ⟨reg b, k, .LSL⟩⟩ =>
    put r (← `($(← get a) &&& $(← shifted b k)))
  | ⟨.W64, .SUB_s (reg r) zr ⟨reg b, k, .LSL⟩⟩ =>
    put r (← `(0 - $(← shifted b k)))
  | ⟨.W32, .LDRB (reg r) _⟩ =>
    put r (← `(CPU.widen (CPU.State.read $s $(← get .X27))))
  | ⟨.W32, .STRB (reg r) _⟩ =>
    applyOp (← `(CPU.State.write $s $(← get .X27) (CPU.byte $(← get r))))
  | ⟨.W64, .ADD_e (base .X27) (base .X25) (.ext ⟨⟨.W32, reg a⟩, ⟨.UXTH, .E0⟩⟩)⟩ =>
    put .X27 (← `(mask $(← get a)))
  | ⟨.W64, .ADD_e (base r) (base a) (.imm ⟨.int64 k, .S0⟩)⟩ =>
    put r (← `($(← get a) + $(imm k)))
  | ⟨.W64, .SUB_e (base r) (base a) (.imm ⟨.int64 k, .S0⟩)⟩ =>
    put r (← `($(← get a) - $(imm k)))
  | ⟨.W64, .SUBS_e zr (base a) (.imm ⟨.int64 k, .S0⟩)⟩ => cmp a (imm k)
  | ⟨.W64, .ADD_s (reg r) (reg a) ⟨reg b, k, .LSL⟩⟩ =>
    put r (← `($(← get a) + $(← shifted b k)))
  | ⟨.W64, .SUB_s (reg r) (reg a) ⟨reg b, k, .LSL⟩⟩ =>
    put r (← `($(← get a) - $(← shifted b k)))
  | ⟨.W64, .SUBS_s zr (reg a) ⟨reg b, k, .LSL⟩⟩ => cmp a (← shifted b k)
  | ⟨.W64, .UMULH (reg r) (reg a) (reg b)⟩ =>
    put r (← `(CPU.highProduct $(← get a) $(← get b)))
  | ⟨.W64, .MADD (reg r) (reg a) (reg b) zr⟩ =>
    put r (← `($(← get a) * $(← get b)))
  | ⟨.W64, .MADD (reg r) (reg a) (reg b) (reg c)⟩ =>
    put r (← `($(← get a) * $(← get b) + $(← get c)))
  | ⟨.W64, .MSUB (reg r) (reg a) (reg b) (reg c)⟩ =>
    put r (← `($(← get c) - $(← get a) * $(← get b)))
  | ⟨.W64, .UDIV (reg r) (reg a) (reg b)⟩ => put r (← `($(← get a) / $(← get b)))
  | _ => throwError "Unsupported instruction at {addr}"

syntax "verify_pc " num (" .. " num)? : command

elab_rules : command
  | `(verify_pc $lo:num $[.. $hi:num]?) => do
    let start := lo.getNat
    let stop := hi.map TSyntax.getNat |>.getD start
    if start % 4 != 0 || stop % 4 != 0 || stop < start then
      throwError "Expected increasing, aligned program counters"
    for addr in [start : stop + 1 : 4] do
      let some ins := program.code[addr / 4]? | throwError "Invalid PC {addr}"
      step numeric (mkIdent s!"at{addr}".toName) addr ins

macro "verify_pc " lo:ident " .. " hi:ident : command => do
  `(verify_pc $(← Site.number lo):num .. $(← Site.number hi):num)

macro "verify_pc " x:ident : command => do
  `(verify_pc $(← Site.number x):num)

end Verify
end GWBasic.Proofs.Interactive.Entry
