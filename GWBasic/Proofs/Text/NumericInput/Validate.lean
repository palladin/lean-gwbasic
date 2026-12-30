import GWBasic.Proofs.Text.NumericInput.Targets

/-! Check every target before displaying the prompt. The loop pays for each scalar once and each skipped space once, preserving the prompt and the saved request. -/

namespace GWBasic.Proofs.Text.NumericInput

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineState XReg)
open ImageIndex (opcode codeSize)
open Entry.Flow.Input (Intact Keeps Filtering normalized normalLine noSpaces)
open Answer (Resumed Parked)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t v : CPU.State}
  {m u y : MachineState} {pc dst : Int64} {gas n i j reserve : Nat}
  {line bs : List UInt8}
open Entry.Flow (packed size head splitArgs)
open Entry.Flow.Stack (savedBytes word)
open Entry.Flow renaming address → positionOf
open Control (SourceAt Tokens Tail)
open Spec (Code Token spaces Request)
open Statement (Fragment Cursor)
open Expression (Input args rest)
open Entry.Store.Extended (CodeOK)
open Spec.Session (lift)
open Entry (encoded output_match)
variable {xs ys zs : Code} {req : Request} {r : Fragment} {loc : Option Nat}
  {lines : List Spec.Line} {last : Nat} {P : Invariant} {pending : Spec.Pending}
open Entry.Flow.Assignment (name)
open Entry.Flow (space_free)
open Entry (leading)
open Defaults (alpha)
open Statement (delimiter)
variable {i' : Fin 26} {kind : Spec.NumericType} {prompt : String}

theorem check (h : Active w env shadow loc lines textpc%L.checkTarget s m)
    (input : Input r xs) (cur : Cursor last (packed xs) s)
    (n : Nat) (count : (args xs).length ≤ n)
    (enough : reserve+5+45*n+5*size xs ≤ gas) :
    ∃ g t u, reserve ≤ g ∧ Active w env shadow loc lines (targetPC n xs) t u ∧
      Frame s t Scalar.regs ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction n generalizing xs gas s m with
  | zero =>
    have empty : args xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have bad : ¬ alpha (head xs) := by
      have done := (Control.Path.empty input.toTail.toTokens).mp empty
      rcases done with eq|eq|eq <;> rw [eq] <;> decide
    exact Scalar.badName (dst:=textpc%L.checkTarget_4) h cur bad (textstep%L.checkTarget _) (by omega)
  | succ n ih =>
    by_cases valid : alpha (head xs)
    · obtain ⟨g,b,c,ys,i,kind,left,after,fr,ptr,read,_,_,one⟩ :=
        Scalar.call (dst:=textpc%L.checkTarget_4) h input cur valid (textstep%L.checkTarget _)
          (by omega : reserve+5+45*n+20+25+5*size xs ≤ gas)
      obtain ⟨k,t,u,le,ft,atNext,done,two⟩ := Control.Path.test checks after ptr
        (need:=reserve+5+45*n+12+5*size ys) (gas:=g) (by change reserve+5+45*n+12+5*size ys+8 ≤ g;omega)
      rw [separatorPC] at done
      have full := fr.trans (ft.weaken (by decide))
      by_cases endArgs : delimiter (head ys)
      · rw [ite_eq_left endArgs] at done
        rw [targetPC,single read endArgs]
        exact ⟨k,t,u,by omega,done,full,one.trans two⟩
      rw [ite_eq_right endArgs] at done
      by_cases comma : head ys = 44
      · rw [ite_eq_left comma] at done
        obtain ⟨tail,rfl⟩ := Control.Path.symbol read.tail.toTokens comma
        obtain ⟨next,used,_⟩ := read.punct (by decide)
        have sz := read.tail.toTokens.tail.length
        change reserve+5+45*n+12+5*(size tail+1) ≤ k at le
        obtain ⟨j,v,y,lo,hv,fv,pc',three⟩ := Control.Path.callNext done (b:=44) (bs:=packed tail)
          atNext (dst:=textpc%L.checkTarget_40) (textstep%L.checkTarget_36 _)
          (by omega : reserve+5+45*n+5*size (spaces tail)+1+7+leading (packed tail)*5 ≤ k)
        rw [read.tail.toTokens.tail.bytes] at pc'
        obtain ⟨l,rfl⟩ := splitGas j 1
        obtain ⟨z,hz,_,four⟩ := hv.advance (rs:=[]) Frame.refl (textstep%L.checkTarget_40 _) l
        have := used.shorter
        have := read.used.shorter
        obtain ⟨p,q,d,spare,ok,fq,five⟩ := ih (gas:=l) hz next pc' (by omega) (by omega)
        rw [anotherPC read]
        exact ⟨p,q,d,spare,ok,(full.trans (fv.weaken (by decide))).trans fq,
          one.trans (two.trans (three.trans (four.trans five)))⟩
      · rw [ite_eq_right comma] at done
        rw [targetPC,wrongSeparator read endArgs comma]
        exact ⟨k,t,u,by omega,done,full,one.trans two⟩
    · rw [targetPC,invalid input valid]
      exact Scalar.badName (dst:=textpc%L.checkTarget_4) h cur valid (textstep%L.checkTarget _) (by omega)

end GWBasic.Proofs.Text.NumericInput
