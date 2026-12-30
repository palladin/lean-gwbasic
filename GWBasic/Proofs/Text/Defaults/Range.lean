import GWBasic.Proofs.Text.Defaults.Tests

/-! A range is committed only when both of its bounds have been
validated. The successful case records the untouched continuation. -/

namespace GWBasic.Proofs.Text.Defaults

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Screen (Aligned Edge)
open Spec.Session (typeLetter typeRange)
open Interactive.Entry.Flow (split_cons head_cons)

variable {i j need n : Nat} {b : UInt8} {c : Char}

open Control.Path
open Interactive.Entry (compared compared_ge compared_eq leading)

theorem trim (a : Tokens xs) : args (spaces xs) = spaces (args xs) := by
  rw [args,←a.source,split_spaces]

theorem Consumed.less {c : Char} (h : Consumed r c xs ys) :
    (args (spaces ys)).length < (args xs).length := by
  rw [trim h.tail.toTokens,h.high,List.length_cons]
  exact Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le

theorem index_eq (h : alpha b) (eq : b.toNat = 65+i) : index b = .ofNat 64 i := by
  rw [(inRange b).2 h,eq,Nat.add_sub_cancel_left]

inductive Parsed (w : Spec.Workspace) (env : Runtime) (shadow : Spec.Workspace)
    (r : Fragment) (loc : Option Nat) (lines : List Spec.Line) (last : Nat) (xs : Code)
    (gas : Nat) (m : MachineState) : Prop where
  | invalid {g t u} (bad : typeRange (args xs) = none) (enough : 2000000 ≤ g)
      (error : Active w env shadow loc lines textpc%L.syntax t u)
      (same : Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u))
  | success {ys i j g t u} (ok : typeRange (args xs) = some (letter i,letter j,args ys))
      (next : rest xs = rest ys) (less : (args ys).length < (args xs).length)
      (tail : Tail r ys) (edge : Edge ys) (enough : allowance ys+4 ≤ g)
      (done : At w (setRange env (letter i) (letter j)) shadow r loc lines last ys
        textpc%L.defLetter_16 t u)
      (same : Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u))

theorem commit (a : At w env shadow r loc lines last ys textpc%L.defRange s m)
    (tail : Tail r ys) (edge : Edge ys)
    (lo : s.get .X3 = .ofNat 64 i) (hi : s.get .X5 = .ofNat 64 j)
    (le : i ≤ j) (small : j < 26) (budget : allowance ys+110 ≤ n)
    (ok : typeRange (args xs) = some (letter i,letter j,args ys))
    (next : rest xs = rest ys) (less : (args ys).length < (args xs).length)
    (same : Console.cycle .terminal gas (.running none u) = Console.cycle .terminal n (.running none m)) :
    Parsed w env shadow r loc lines last xs gas u := by
  obtain ⟨g,t,b,enough,done,eq⟩ := runRange a tail lo hi le small
    (gas := n) (need := allowance ys + 4) budget
  exact .success ok next less tail edge enough done (same.trans eq)

theorem single (h : typeLetter (args xs) = some (letter i,args ys))
    (valid : Tokens ys) (no : head ys ≠ 45) :
    typeRange (args xs) = some (letter i,letter i,args ys) := by
  have ne : ∀ zs, args ys ≠ .char '-' :: zs := fun zs e => no ((valid.begins 45).mpr ⟨zs,e⟩)
  rw [typeRange,h]
  generalize args ys = ds at ne ⊢
  cases ds with
  | nil => rfl
  | cons d ds =>
    cases d with
    | char d =>
      have diff : d ≠ '-' := by intro eq;subst d;exact ne ds rfl
      simp
    | _ => rfl

theorem upper (h : typeLetter (args xs) = some (letter i,.char '-' :: args ys))
    (valid : Tokens ys) :
    typeRange (args xs) =
      (do
        let (b,tail) ← typeLetter (args (spaces ys))
        guard (letter i ≤ b)
        return (letter i,b,tail)) := by
  rw [typeRange,h,trim valid]
  rfl

theorem ordered (hi : i < 26) (hj : j < 26) :
    letter i ≤ letter j ↔ i ≤ j := by
  have all : ∀ i j : Fin 26, letter i.val ≤ letter j.val ↔ i.val ≤ j.val := by decide +kernel
  exact all ⟨i,hi⟩ ⟨j,hj⟩


end GWBasic.Proofs.Text.Defaults
