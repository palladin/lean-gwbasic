import GWBasic.Proofs.Text.Expression.Builtin.Val.Based

/-! An H selects hexadecimal. O and an omitted prefix select octal, with either letter case accepted. -/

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

open Spec.Parser (unsigned)
variable {base acc a : Nat}


def isH (b : UInt8) := (Char.ofNat b.toNat).toUpper == 'H'
def isO (b : UInt8) := (Char.ofNat b.toNat).toUpper == 'O'

def baseOf (b : UInt8) : Nat := if isH b then 16 else 8
def headerPC (b : UInt8) : Int64 := if isH b || isO b then textpc%L.valueSkip else textpc%L.valueBased

theorem select (byte : s.get .X0 = CPU.widen b) (data : Acc s 8 0) :
    ∃ t, Path 6 textpc%L.valueRadix_32 s (headerPC b) t ∧ Frame s t [.X0,.X8] ∧
      Acc t (baseOf b) 0 := by
  have p := steps% L.valueRadix_32 .. L.valueRadix_40 from s
  have eq : (CPU.widen b ||| 32) = 111 ↔ isO b :=
    (by decide +kernel : ∀ b : UInt8, (CPU.widen b ||| 32) = 111 ↔ isO b) b
  have he : (CPU.widen b ||| 32) = 104 ↔ isH b :=
    (by decide +kernel : ∀ b : UInt8, (CPU.widen b ||| 32) = 104 ↔ isH b) b
  simp only [compared_eq,get_put,ite_true,byte,beq_iff_eq,eq] at p
  by_cases oct : isO b
  · have no : isH b = false := Bool.eq_false_iff.mpr (fun x => by
      have := (eq.mpr oct).symm.trans (he.mpr x);contradiction)
    rw [ite_eq_left oct] at p
    simp only [headerPC,baseOf,oct,no,Bool.false_or,ite_true,Bool.false_eq_true,ite_false]
    exact ⟨_,p.extend (by decide),(Frame.refl.put (by decide)).cmp,
      data.keep ((Frame.refl.put (rs:=[.X0]) (by decide)).cmp)⟩
  rw [ite_eq_right oct] at p
  have q := extendStep (extendStep p (textstep%L.valueRadix_44 _)) (textstep%L.valueRadix_48 _)
  simp only [compared_eq,get_compared,get_put,ite_true,Bool.not_eq_true',← Bool.not_eq_true,beq_iff_eq,he] at q
  by_cases hex : isH b
  · rw [ite_eq_right (fun h => h hex)] at q
    have r := extendStep q (textstep%L.valueRadix_52 _)
    simp only [headerPC,baseOf,hex,Bool.true_or,ite_true]
    refine ⟨_,r,?_,Or.inr rfl,?_,by decide,?_,?_,?_⟩
    · keep_registers
    all_goals simp [get_put,get_compared,data.tag,data.num,data.sign]
  · rw [ite_eq_left hex] at q
    simp [headerPC,baseOf,hex,oct]
    exact ⟨_,q.extend (by decide),((Frame.refl.put (by decide)).cmp).cmp,
      data.keep (((Frame.refl.put (rs:=[.X0]) (by decide)).cmp).cmp)⟩

theorem selected (h : At n (headerPC (bs.headD 0)) s m) (data : Acc s (baseOf (bs.headD 0)) 0)
    (src : Remaining s j bs) (fuel : need+16*bs.length+17 ≤ gas) :
    Parsed n need gas s m false (Spec.Expression.valRadix (chars bs)) := by
  rw [source]
  cases bs with
  | nil => exact based [] h data src (by omega)
  | cons b bs =>
    rw [List.length_cons] at fuel
    by_cases hex : isH b
    · simp [headerPC,baseOf,header,isH,isO,show (Char.ofNat b.toNat).toUpper == 'H' from hex] at h data ⊢
      obtain ⟨k,rfl⟩ := splitGas gas 1
      obtain ⟨t,u,fr,last,next,ku,eq⟩ := advance h src k
      exact (based bs last (data.keep fr) next (gas:=k) (by omega)).pre (.frame fr) ku eq
    by_cases oct : isO b
    · unfold isO at oct;unfold isH at hex
      simp [headerPC,baseOf,header,isH,isO,hex,oct] at h data ⊢
      obtain ⟨k,rfl⟩ := splitGas gas 1
      obtain ⟨t,u,fr,last,next,ku,eq⟩ := advance h src k
      exact (based bs last (data.keep fr) next (gas:=k) (by omega)).pre (.frame fr) ku eq
    unfold isO at oct;unfold isH at hex
    simp [headerPC,baseOf,header,isH,isO,hex,oct] at h data ⊢
    exact based (b::bs) h data src (by simp;omega)

end GWBasic.Proofs.Text.Expression.Builtin.Val
