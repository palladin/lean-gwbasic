import GWBasic.Proofs.Text.Expression.Symbols.Suffix

/-! The symbolic reader implements Spec.symbol, including the default chosen by DEFDBL. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}


theorem spelling_eq (i : Fin 26) (cs : List Char) :
    ((String.ofList (spelling i cs)).take 40).copy = name i cs := by
  apply String.toList_inj.mp
  simp [name,String.toList_copy_take]

theorem read (h : Name r letter cs xs) (done : Action.Done (Symbol × Code)) :
    perform .terminal (env.state w pending) loc env (Spec.symbol (args (source letter cs xs))) done =
      done env (env.state w pending) (symbol env letter cs xs,args (spaces (after xs))) := by
  have t := h.tail.toTokens
  have id := h.read
  rw [h.split] at id ⊢
  rw [trimmed (suffix h).2.2.1]
  change perform _ _ _ _ (Spec.symbol (.char (initial letter) :: text cs (args xs))) _ = _
  change Spec.identifier (.char (initial letter) :: text cs (args xs)) = _ at id
  rw [Spec.symbol]
  simp only [alpha,id,Bool.eq_false_iff.mpr h.plain,Bool.not_false,spelling_eq]
  by_cases test : explicit (head xs)
  · rcases (suffixByte _).mp test with eq|eq|eq|eq
    all_goals
      obtain ⟨ys,rfl⟩ := Control.Path.symbol t eq
      simp only [symbol,kind,after,eq,List.tail_cons]
      rfl
  · have no := mt (suffixByte _).mpr test
    simp only [not_or] at no
    obtain ⟨a,b,c,d⟩ := no
    have dollar := mt (t.begins 36).mpr a
    have percent := mt (t.begins 37).mpr b
    have hash := mt (t.begins 35).mpr c
    have bang := mt (t.begins 33).mpr d
    rw [after,ite_eq_right test,symbol,kind,ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d]
    change ¬ ∃ ys, args xs = .char '$' :: ys at dollar
    change ¬ ∃ ys, args xs = .char '%' :: ys at percent
    change ¬ ∃ ys, args xs = .char '#' :: ys at hash
    change ¬ ∃ ys, args xs = .char '!' :: ys at bang
    split
    · rename_i eq;exact False.elim (dollar ⟨_,eq⟩)
    · rename_i eq;exact False.elim (percent ⟨_,eq⟩)
    · rename_i eq;exact False.elim (hash ⟨_,eq⟩)
    · rename_i eq;exact False.elim (bang ⟨_,eq⟩)
    · rfl

end GWBasic.Proofs.Text.Expression.Symbols
