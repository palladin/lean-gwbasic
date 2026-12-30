import GWBasic.Proofs.Text.Expression.Builtin.Val.Result

/-! Lift the decimal prefix recognizer, including a possible overflow warning, to the physical text interpreter. -/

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


open Entry.Scan.Extended (region)

def begins (b : UInt8) := b = 46 ∨ digit b
instance (b : UInt8) : Decidable (begins b) := by unfold begins;infer_instance

theorem starts (b : UInt8) :
    (Char.ofNat b.toNat).isDigit || Char.ofNat b.toNat == '.' ↔ begins b := by
  revert b;decide +kernel

theorem number {line : Word} (h : At n textpc%L.decimalStart s m)
    (buf : InputAt s j (b::bs)) (start : begins b)
    (mark : s.get .X7 = 65533) (dest : s.get .X3 = 63600) (flag : s.get .X12 = 0)
    (fuel : need+786432 ≤ gas) : ParsedAt n need gas s m neg line (decimal neg (b::bs)) := by
  have tape : Entry.Scan.Extended.Decimal.Val.Tape s 65533 j (b::bs) [] false s := by
    refine ⟨⟨fun h _ => h,fun h _ _ => h,fun _ _ => rfl⟩,mark,buf.size,?_,buf.data,buf.pos,dest,flag⟩
    have := buf.size;rw [List.length_nil];omega
  obtain ⟨v,tail,warn,rest,_,spec,⟨g,t,le,kept,held,sign,done⟩,run⟩ :=
    Entry.Scan.Extended.Decimal.Val.correct tape buf.head start fuel
  have head : (Char.ofNat b.toNat).isDigit || Char.ofNat b.toNat == '.' := (starts b).mpr start
  have result : decimal neg (b::bs) = reply neg warn v := by
    unfold decimal
    rw [spec]
    simp only [chars,List.map_cons,List.head?_cons,head]
    rfl
  rw [result]
  have small : neg = true → v ≠ .integer (-32768) := by
    intro _ bad
    subst v
    exact (by decide : (0 : Word) ≠ signWord (Value.integer (-32768)).negative) (sign.symm.trans held.1)
  have path : Block.run region gas (located textpc%L.decimalStart s) =
      output (message warn) (Block.stop g (located textpc%L.valDone t)) := by
    rw [done] at run
    have exit := Block.exit (region:=region) (pc:=textpc%L.valDone) (by decide +kernel) g t
    change Entry.Scan.Extended.exec g textpc%L.valDone t = _ at exit
    rw [exit] at run
    cases warn <;> exact run
  obtain ⟨u,rep,upper,_,eq⟩ := Block.emits h.rep path
  exact .ok (by omega) (.decimal kept) ⟨rep,h.area.upper upper⟩ upper held small eq

end GWBasic.Proofs.Text.Expression.Builtin.Val
