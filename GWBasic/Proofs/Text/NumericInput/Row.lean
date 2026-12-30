import GWBasic.Proofs.Text.NumericInput.Separators

/-! The validation pass runs without writes. Even an invalid final field leaves every variable and the saved request unchanged. -/

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Screen (Aligned)
variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value}
open Core
open Entry (Frame get_put get_compared compared compared_eq compared_ge located leading splitGas)
open Entry.Flow.Input (passId passKeep signed atomRegs fieldRegs Field Malformed noneBad)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more nextRegs)
open Kraken.AArch64 (XReg)
variable {s t u : CPU.State} {b : UInt8} {gas last n k : Nat} {pc dst next : Int64}
  {neg : Bool} {rs : List XReg} {field : Field}
open Statement (Fragment Rest)
open Expression (Input args rest PointerAt)
open Entry.Flow.Assignment (name)
open Entry.Flow renaming address → positionOf
open Spec (NumericType Request Variable)
variable {r : Fragment} {i : Fin 26} {kind : NumericType} {tail ds : Code}
  {names : List Variable} {req : Request} {stop : Nat}
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {m u' : Kraken.AArch64.MachineState} {reg : XReg}
open Entry.Flow.Input (pairRegs)
open Entry.Flow.Input (lastSpec moreSpec missing)

verify_text L.inputValue .. L.inputValue_8

def exitPC (names : List Variable) (ys : Code) : Int64 :=
  if (Spec.fields names (unpack ys)).isSome then textpc%L.lastField_8 else textpc%L.redoInput

private theorem skipWrite (mode : s.get .X6 = 63995) :
    ∃ t, Path 3 textpc%L.inputValue s textpc%L.fieldEnd t ∧ Frame s t [.X0] := by
  have path := steps% L.inputValue .. L.inputValue_8 from s
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    mode,beq_self_eq_true] at path
  exact ⟨_,path,(Frame.refl.put (by decide)).cmp⟩

theorem noComma (src : Normalized ys) (bad : head ys ≠ 44) :
    ¬ ∃ zs, unpack ys = .char ',' :: zs :=
  mt (Entry.Flow.head_char (b:=44) src.tokens.ascii (by decide) (by decide)).mpr
    (mt (src.tokens.symbol 44).mp bad)

theorem validateRow (atPair : PairAt last stop xs ys s) (src : Names r xs tail names)
    (mode : s.get .X6 = 63995) :
    ∃ t, Path (550*size xs + cost ys) textpc%L.inputField s (exitPC names ys) t ∧
      Frame s t pairRegs := by
  induction names generalizing xs ys s with
  | nil => exact False.elim (src.nonempty rfl)
  | cons x names ih =>
    obtain ⟨k,a,ds,i,kind,rest,le,path,fa,buf,lt,eq,r,_,ptr,read⟩ := pair atPair src (.inl mode)
    cases eq
    cases read with
    | bad step ft fail =>
      rw [exitPC,Entry.Flow.Input.invalid fail rfl]
      exact ⟨_,(path.add step).extend (by omega),fa.trans (ft.weaken (by decide))⟩
    | @done b value zs price left step fb ok source cur _ =>
      have f := fa.trans (fb.weaken (by decide))
      obtain ⟨t,skip,ft⟩ := skipWrite ((f.reg .X6 (by decide)).trans mode)
      have prefixPath := (path.add step).add skip
      have fr := f.trans (ft.weaken (by decide))
      have prog := buf.same (ft.mem.trans fb.mem)
      have addr := (ft.reg .X3 (by decide)).trans ((fb.reg _ (by decide)).trans ptr)
      have data := keep cur ft
      cases r with
      | last edge =>
        obtain ⟨u,last,fu⟩ := lastField prog addr source data edge
        rw [exitPC,lastSpec ok]
        split
        · rename_i e; rw [ite_eq_left e] at last
          exact ⟨u,(prefixPath.add last).extend (by omega),fr.trans (fu.weaken (by decide))⟩
        · rename_i e; rw [ite_eq_right e] at last
          exact ⟨u,(prefixPath.add last).extend (by omega),fr.trans (fu.weaken (by decide))⟩
      | @more ds _ h =>
        by_cases sep : head zs = 44
        · obtain ⟨zs,eq⟩ := Control.Path.symbol source.tokens sep
          change _ = Token.char ',' :: zs at eq
          cases eq
          obtain ⟨u,more,fu,next⟩ := commas prog addr source data atPair.high
          have all := fr.trans (fu.weaken (by decide))
          obtain ⟨w,run,fw⟩ := ih next h ((all.reg _ (by decide)).trans mode)
          have same : exitPC (name i kind :: names) ys = exitPC names zs := by
            change Spec.field (unpack ys) = some (value,.char ',' :: unpack zs) at ok
            simp [exitPC,moreSpec ok h.nonempty]
          rw [same]
          have := cost_tail (.char ',') zs
          have := Entry.Flow.size_le (List.suffix_cons (.char ',') ds)
          exact ⟨w,((prefixPath.add more).add run).extend (by omega),all.trans fw⟩
        obtain ⟨u,test,fu⟩ := commaTest prog addr data
        rw [ite_eq_right sep] at test
        rw [exitPC,missing ok h.nonempty (noComma source sep)]
        exact ⟨u,(prefixPath.add test).extend (by omega),fr.trans (fu.weaken (by decide))⟩

end GWBasic.Proofs.Text.NumericInput
