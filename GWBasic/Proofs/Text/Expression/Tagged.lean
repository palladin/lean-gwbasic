import GWBasic.Proofs.Text.Expression.Path

/-! A group of tests which all produce the same tag. The MOVZ
instruction and each comparison are checked against the text image. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}

open Temps (At)
open Control.Path (exec more exactSteps)
open Interactive.Entry hiding exec more


variable {b : UInt8}


theorem Path.tag {check : Int64} {cases : List Test.Case} {v : Word} {reg : XReg}
    (init : Block.atInstruction pc s = .ok (.internal,located check (s.put reg v)))
    (checks : Test.Checks exec .X1 dst check cases)
    (ch : s.get .X1 = CPU.widen b) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (different : reg ≠ .X1 := by decide) :
    ∃ t, Frame s t [reg] ∧ t.get reg = v ∧
      Path (1+cases.length*2) pc s (Test.select dst (CPU.widen b) cases) t := by
  obtain ⟨t,fr,path⟩ := Path.test checks (s.put reg v)
  rw [get_put,ite_eq_right different,ch] at path
  exact ⟨t,(Frame.refl.put (by simp)).trans (fr.weaken (by simp)),
    by rw [fr.reg _ (by simp),get_put,ite_eq_left rfl],(Path.step init plain).add path⟩

namespace Unary

open Spec (NumericType)
open Packed (width)

verify_text L.unary .. L.unary_80

private def tests : List Test.Case :=
  [⟨.eq,0,textpc%L.missing⟩,⟨.eq,39,textpc%L.missing⟩,⟨.eq,58,textpc%L.missing⟩,
   ⟨.eq,43,textpc%L.pushOperator⟩,⟨.eq,45,textpc%L.pushOperator⟩,⟨.eq,40,textpc%L.pushOperator⟩]

private theorem checks : Test.Checks exec .X1 textpc%L.unary_48 textpc%L.unary tests := by
  text_chain L.unary to L.unary_48

def start (b : UInt8) : Int64 :=
  if b = 0 ∨ b = 39 ∨ b = 58 then textpc%L.missing
  else if b = 43 ∨ b = 45 ∨ b = 40 then textpc%L.pushOperator else textpc%L.unary_48

private theorem target : ∀ b : UInt8,
    Test.select textpc%L.unary_48 (CPU.widen b) tests = start b := by decide +kernel

theorem dispatch (h : At n textpc%L.unary s m) (ch : s.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [] ∧ At n (start b) t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+12) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨t,fr,path⟩ := Path.test checks s
  rw [ch,target] at path
  obtain ⟨g,u,le,atEnd,kept,eq⟩ := h.walk path gas
  exact ⟨g,t,u,le,fr,atEnd,kept,eq⟩

def conversion (b : UInt8) : Option NumericType :=
  if b = 216 then some .integer else if b = 217 then some .single
  else if b = 218 then some .double else none

private theorem intTest : Test.Checks exec .X1 textpc%L.unary_60 textpc%L.unary_52
    [⟨.eq,216,textpc%L.conversionCall⟩] := by text_chain L.unary_52 to L.unary_60
private theorem singleTest : Test.Checks exec .X1 textpc%L.unary_72 textpc%L.unary_64
    [⟨.eq,217,textpc%L.conversionCall⟩] := by text_chain L.unary_64 to L.unary_72
private theorem doubleTest : Test.Checks exec .X1 textpc%L.conversionCall textpc%L.unary_76
    [⟨.ne,218,textpc%L.primary⟩] := by text_chain L.unary_76 to L.conversionCall

theorem choose (ch : s.get .X1 = CPU.widen b) :
    ∃ t, Frame s t [.X8] ∧ (∀ k, conversion b = some k → t.get .X8 = width k) ∧
      Path 9 textpc%L.unary_48 s
        (if (conversion b).isSome then textpc%L.conversionCall else textpc%L.primary) t := by
  obtain ⟨a,fr,tag,path⟩ := Path.tag (textstep%L.unary_48 s) intTest ch
  have cmp (i : UInt8) : (CPU.widen b == CPU.widen i) = true ↔ b = i :=
    beq_iff_eq.trans Scan.byte_eq
  have eq := cmp 216
  change (CPU.widen b == 216) = true ↔ _ at eq
  simp only [Test.select,Test.Case.holds,eq] at path
  unfold conversion
  by_cases int : b = 216
  · rw [ite_eq_left int] at path ⊢
    exact ⟨a,fr,fun _ e => by cases e;exact tag,path.extend (by decide)⟩
  rw [ite_eq_right int] at path ⊢
  obtain ⟨d,fr',tag',next⟩ := Path.tag (textstep%L.unary_60 a) singleTest ((fr.reg _ (by decide)).trans ch)
  have eq := cmp 217
  change (CPU.widen b == 217) = true ↔ _ at eq
  simp only [Test.select,Test.Case.holds,eq] at next
  by_cases single : b = 217
  · rw [ite_eq_left single] at next ⊢
    exact ⟨d,fr.trans fr',fun _ e => by cases e;exact tag',(path.add next).extend (by decide)⟩
  rw [ite_eq_right single] at next ⊢
  obtain ⟨z,fr'',tag'',last⟩ := Path.tag (textstep%L.unary_72 d) doubleTest
    (((fr.trans fr').reg _ (by decide)).trans ch)
  have ne : (!(CPU.widen b == 218)) = true ↔ b ≠ 218 :=
    (by decide +kernel : ∀ b : UInt8, (!(CPU.widen b == 218)) = true ↔ b ≠ 218) b
  simp only [Test.select,Test.Case.holds,ne] at last
  refine ⟨z,(fr.trans fr').trans fr'',?_,?_⟩
  · intro k e
    split at e <;> cases e
    exact tag''
  · by_cases dbl : b = 218
    · rw [ite_eq_left dbl]; rw [ite_eq_right (fun no => no dbl)] at last
      exact (path.add next).add last
    · rw [ite_eq_right dbl]; rw [ite_eq_left dbl] at last
      exact (path.add next).add last

end Unary


end GWBasic.Proofs.Text.Expression
