import GWBasic.Proofs.Text.Expression.Builtin.Call

/-! Separate the multi-argument calls before checking the closing parenthesis for unary functions. -/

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


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)

open Control.Path (exec)
open Control.Path renaming more → silent
open Interactive.Entry hiding exec more

private theorem more {t : CPU.State} {pc dst : Int64} {gas : Nat} {s : CPU.State}
    (step : Block.atInstruction pc s = .ok (.internal,located dst t))
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) : exec (gas+1) pc s = exec gas dst t :=
  silent step (by simp [Control.Path.region,plain])


verify_text L.functionOpen_20 .. L.functionOpen_96

def site : Fn → Int64
  | .chr => textpc%L.character
  | .string => textpc%L.repeatString
  | .asc => textpc%L.asciiCode
  | .val => textpc%L.parseValue
  | .mid => textpc%L.substring
  | .str => textpc%L.numberString
  | .int => textpc%L.floorValue
  | .peek => textpc%L.peekByte
  | .len => textpc%L.functionOpen_100

private def multi : List Test.Case := [
  ⟨.eq,201,textpc%L.repeatString⟩,⟨.eq,206,textpc%L.substring⟩]

private def single : List Test.Case := [
  ⟨.eq,200,textpc%L.character⟩,⟨.eq,202,textpc%L.asciiCode⟩,
  ⟨.eq,203,textpc%L.parseValue⟩,⟨.eq,208,textpc%L.numberString⟩,
  ⟨.eq,211,textpc%L.floorValue⟩,⟨.eq,212,textpc%L.peekByte⟩,
  ⟨.ne,213,textpc%L.syntax⟩]

private theorem many : Test.Checks exec .X3 textpc%L.functionOpen_36 textpc%L.functionOpen_20 multi := by
  text_chain L.functionOpen_20 to L.functionOpen_36

private theorem one : Test.Checks exec .X3 textpc%L.functionOpen_100 textpc%L.functionOpen_44 single := by
  text_chain L.functionOpen_44 to L.functionOpen_100

def CorrectArity (f : Fn) (xs : Code) := multiple f = true ∨ head xs = 41

instance (f : Fn) (xs : Code) : Decidable (CorrectArity f xs) := by unfold CorrectArity;infer_instance

theorem route (tag : s.get .X3 = CPU.widen f.byte) (ch : s.get .X1 = CPU.widen (head xs)) :
    ∃ t, Frame s t [] ∧ Path 20 textpc%L.functionOpen_20 s
      (if CorrectArity f xs then site f else textpc%L.syntax) t := by
  obtain ⟨t,fr,path⟩ := Path.test many s
  have eq : Test.select textpc%L.functionOpen_36 (CPU.widen f.byte) multi =
      if multiple f then site f else textpc%L.functionOpen_36 := by cases f <;> rfl
  rw [tag,eq] at path
  by_cases many : multiple f = true
  · rw [ite_eq_left many] at path
    rw [ite_eq_left (show CorrectArity f xs from Or.inl many)]
    exact ⟨t,fr,path.extend (by decide)⟩
  rw [ite_eq_right many] at path
  let a := compared t .X1 41
  have check : (!a.equal) = true ↔ head xs ≠ 41 := by
    simp only [a,compared_eq,fr.reg _ (by decide : XReg.X1 ∉ ([] : List XReg)),ch,
      Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (Scan.byte_eq (v := 41))
  have p := (path.add (Path.step (textstep%L.functionOpen_36 t))).add
    (Path.step (textstep%L.functionOpen_40 a))
  by_cases close : head xs = 41
  case neg =>
    rw [ite_eq_left (check.mpr close)] at p
    rw [ite_eq_right (show ¬CorrectArity f xs from not_or.mpr ⟨many,close⟩)]
    exact ⟨a,fr.cmp,p.extend (by decide)⟩
  rw [ite_eq_right (mt check.mp (fun no => no close))] at p
  rw [ite_eq_left (show CorrectArity f xs from Or.inr close)]
  obtain ⟨z,fz,endPath⟩ := Path.test one a
  have result : Test.select textpc%L.functionOpen_100 (CPU.widen f.byte) single = site f := by
    cases f <;> first | rfl | exact False.elim (many rfl)
  have read : a.get .X3 = CPU.widen f.byte := (fr.reg _ (by decide)).trans tag
  rw [read,result] at endPath
  exact ⟨z,fr.cmp.trans fz,p.add endPath⟩

end Builtin

end GWBasic.Proofs.Text.Expression
