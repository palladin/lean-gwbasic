import GWBasic.Proofs.Text.Expression.Binary.Logic.Machine

/-! A nonnegative result is already a magnitude. Negative results require a negation and the sign bit. -/

namespace GWBasic.Proofs.Text.Expression

namespace Binary

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code Value)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {op : Infix} {left right : Datum}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}

namespace Logic

open Interactive.Entry.Packed (Holds signWord width)
open Interactive.Entry.Scan.Extended.Arithmetic.IntDivision (negative)
variable {l r' : Int16} {isAnd : Bool} {v z : Word}

open Machine (reg zr)
open ImageIndex (opcode codeSize)
variable {r₁ r₂ : XReg}


verify_text L.logicalSign .. L.logicalSign_16
verify_text L.logicalSign_24 .. L.logicalSign_28

abbrev finalRegs : List XReg := [.X0,.X14,.X17,.X23]

theorem test (s : CPU.State) :
    ∃ t, Frame s t [.X0,.X14,.X23] ∧ t.get .X23 = 0 ∧
      exec 5 textpc%L.logicalSign s = exec 0
        (if s.get .X17 < 32768 then textpc%L.atomReady else textpc%L.logicalSign_20) t := by
  rw [silent (textstep%L.logicalSign _),
    silent (textstep%L.logicalSign_4 _),
    silent (textstep%L.logicalSign_8 _),
    silent (textstep%L.logicalSign_12 _),
    silent (textstep%L.logicalSign_16 _)]
  simp only [get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    compared_ge,Bool.not_eq_true',decide_eq_false_iff_not,BitVec.not_le]
  refine ⟨_,?_,?_,rfl⟩
  · keep_registers
  · simp [get_put,get_compared]

theorem finish (h : At n textpc%L.logicalSign s m) (val : s.get .X17 = bits l)
    (code : s.get .X15 = 2) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t finalRegs ∧ At n textpc%L.atomReady t u ∧
      Holds t (.integer l) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+8) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨c,fr,zero,path⟩ := test s
  rw [val] at path
  have mag := (fr.reg .X17 (by decide)).trans val
  have len := (fr.reg .X15 (by decide)).trans code
  rcases signedBounds l with ⟨small,abs,sg⟩ | ⟨big,abs,sg⟩
  · rw [ite_eq_left small] at path
    obtain ⟨u,last,k,eq⟩ := h.path path (gas+3)
    refine ⟨gas+3,c,u,by omega,fr.weaken (by decide),last,⟨?_,len,by rw [mag];exact abs⟩,k,eq⟩
    change c.get .X23 = signWord (negative l)
    rw [sg];exact zero
  · rw [ite_eq_right (BitVec.not_lt.mpr big)] at path
    obtain ⟨b,hb,kb,x⟩ := h.path path (gas+3)
    obtain ⟨v,hv,kv,y⟩ := negate hb .X17 (gas+2)
    let d := c.put .X17 (0 - c.get .X17)
    let t := d.put .X23 1
    have run := (silent (gas := 1) (textstep%L.logicalSign_24 d)).trans
      (silent (gas := 0) (textstep%L.logicalSign_28 t))
    obtain ⟨u,last,ku,z⟩ := hv.path run gas
    have ft : Frame s t finalRegs := ((fr.weaken (by decide)).put (by decide)).put (by decide)
    refine ⟨gas,t,u,by omega,ft,last,⟨?_,(ft.reg _ (by decide)).trans code,?_⟩,
      kb.trans (kv.trans ku),(x.trans y).trans z⟩
    · change t.get .X23 = signWord (negative l)
      simp [t,get_put,sg,signWord]
    · simp only [t,d,get_put,ite_true,reduceCtorEq,ite_false,mag];exact abs

end Logic

end Binary

end GWBasic.Proofs.Text.Expression
