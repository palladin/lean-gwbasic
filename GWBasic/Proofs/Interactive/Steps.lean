import GWBasic.Proofs.Interactive.Layout
import GWBasic.Proofs.Interactive.Storage

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.AArch64

def located (pc : Int64) (s : CPU.State) : CPU.State := {s with pc}

def compared (s : CPU.State) (r : Kraken.AArch64.XReg) (value : Word) : CPU.State :=
  {s with
    equal := s.get r == value
    ge := decide (value ≤ s.get r)
    signedLT := decide ((s.get r).toInt < value.toInt)}

def atInstruction (pc : Int64) (s : CPU.State) :=
  CPU.transition .terminal program { s with pc }

def decode (labels : Kraken.Labels) (n i : Nat) (ins : Kraken.AArch64.Instr)
    (s : CPU.State) (e : Event) : Except String (Event × CPU.State) :=
  match CPU.rule labels n i ins with
  | none => .error "Unsupported command instruction"
  | some spec => .ok (e, spec.eval s)

theorem fetch (pc : Int64) (ok : index pc < codeSize) (s : CPU.State) :
    atInstruction pc s =
      decode program.labels codeSize (index pc) (opcode pc) { s with pc }
        (match portAt pc with
         | none => .internal
         | some p => event .terminal p (CPU.byte (s.get .X0))) := by
  obtain ⟨ins, port⟩ := atPC pc ok
  rw [← size]
  simp only [atInstruction, CPU.transition, ins, observe, port, decode]
  cases CPU.rule program.labels program.code.size (index pc) (opcode pc) <;> rfl

variable (s : CPU.State)

theorem jump {l : Kraken.Labels} {n i : Nat} {name : String} {dst : Int64}
    (addr : l.label? name = some dst) (ok : addressOK n dst) :
    decode l n i ⟨.W64, .B (.label name)⟩ s .internal =
      .ok (.internal, {s with pc := dst}) := by
  unfold decode
  rw [show CPU.rule l n i ⟨.W64, .B (.label name)⟩ = @CPU.jump l n i name from rfl]
  generalize eq : @CPU.jump l n i name = x
  unfold CPU.jump at eq
  split at eq <;> rename_i pc <;> rw [addr] at pc
  · contradiction
  · cases pc; rw [dite_eq_left ok] at eq; subst x; rfl

theorem call {l : Kraken.Labels} {n i : Nat} {name : String} {dst : Int64}
    (addr : l.label? name = some dst) (ok : i + 1 < n ∧ addressOK n dst) :
    decode l n i ⟨.W64, .BL (.label name)⟩ s .internal =
      .ok (.internal, ({s with pc := dst} : CPU.State).put .X30 (s.pc + 4).toUInt64.toBitVec) := by
  unfold decode
  rw [show CPU.rule l n i ⟨.W64, .BL (.label name)⟩ = @CPU.call l n i name from rfl]
  generalize eq : @CPU.call l n i name = x
  unfold CPU.call at eq
  split at eq <;> rename_i pc <;> rw [addr] at pc
  · contradiction
  · cases pc; rw [dite_eq_left ok] at eq; subst x; rfl

theorem conditional {l : Kraken.Labels} {n i : Nat} {name : String} {dst : Int64}
    (cc : Kraken.AArch64.CondCode) (test : CPU.State → Bool)
    (agrees : ∀ {s d}, CPU.DataRep s d → cc.interp d.status = test s)
    (decodeBranch : CPU.rule l n i ⟨.W64, .B_cond cc (.label name)⟩ =
      @CPU.branch l n i name cc test agrees)
    (addr : l.label? name = some dst) (ok : i + 1 < n ∧ addressOK n dst) :
    decode l n i ⟨.W64, .B_cond cc (.label name)⟩ s .internal =
      .ok (.internal, {s with pc := if test s then dst else s.pc + 4}) := by
  unfold decode
  rw [decodeBranch]
  generalize eq : @CPU.branch l n i name cc test agrees = x
  unfold CPU.branch at eq
  split at eq <;> rename_i pc <;> rw [addr] at pc
  · contradiction
  · cases pc; rw [dite_eq_left ok] at eq; subst x; rfl

theorem zeroBranch {l : Kraken.Labels} {n i : Nat} {name : String} {dst : Int64}
    (r : Kraken.AArch64.XReg) (nz : Bool)
    (addr : l.label? name = some dst) (ok : i + 1 < n ∧ addressOK n dst) :
    decode l n i (if nz then ⟨.W64, .CBNZ (Machine.reg r) (.label name)⟩
      else ⟨.W64, .CBZ (Machine.reg r) (.label name)⟩) s .internal =
      .ok (.internal, {s with pc :=
        if (if nz then s.get r != 0 else s.get r == 0) then dst else s.pc+4}) := by
  unfold decode
  rw [show CPU.rule l n i (if nz then ⟨.W64, .CBNZ (Machine.reg r) (.label name)⟩
    else ⟨.W64, .CBZ (Machine.reg r) (.label name)⟩) = @CPU.zeroBranch l n i r name nz
    by cases nz <;> rfl]
  generalize eq : @CPU.zeroBranch l n i r name nz = x
  unfold CPU.zeroBranch at eq
  split at eq <;> rename_i pc <;> rw [addr] at pc
  · contradiction
  · cases pc; rw [dite_eq_left ok] at eq; subst x; rfl

end GWBasic.Proofs.Interactive.Entry
