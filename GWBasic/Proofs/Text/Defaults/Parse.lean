import GWBasic.Proofs.Text.Defaults.Tests

namespace GWBasic.Proofs.Text.Defaults

open Core AArch64 Interactive
open Control (Active Tail Tokens)
open Interactive.Entry (splitGas)
open Kraken.AArch64 (MachineData MachineState)
open Interactive.Entry.Flow (head split_spaces)
open Statement (Fragment)
open Spec (Code spaces)
open Screen (Aligned Edge)
open Spec.Session (typeLetter typeRange)
open Control.Path

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs ys : Code} {last : Nat} {i j need n : Nat} {b : UInt8} {c : Char}

/-! A range is committed only when both of its bounds have been
validated. The successful case records the untouched continuation. -/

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

/-! Complete decoding of one range, including reversed ranges and
a missing endpoint. No input or break decisions are fixed here. -/

theorem endpoint (h : At w env shadow r loc lines last ys textpc%L.defineDouble_36 s m)
    (tail : Tail r ys) (align : Aligned ys) (lo : s.get .X3 = .ofNat 64 i) (hi : i < 26)
    (budget : allowance ys+180 ≤ n)
    (eq : typeRange (args xs) =
      (do
        let (b,tail) ← typeLetter (args ys)
        guard (letter i ≤ b)
        return (letter i,b,tail)))
    (next : rest xs = rest ys) (less : (args ys).length < (args xs).length)
    (same : Console.cycle .terminal gas (.running none u) = Console.cycle .terminal n (.running none m)) :
    Parsed w env shadow r loc lines last xs gas u := by
  obtain ⟨k,rfl⟩ := splitGas n 3
  obtain ⟨t,b,checked,idx,keep,step⟩ := second h k
  have one := same.trans step
  by_cases yes : alpha (head ys)
  · rw [ite_eq_left yes] at checked
    obtain ⟨zs,j,hj,byte,eaten,edge,read⟩ := goodLetter tail align yes
    rw [read] at eq
    rw [index_eq yes byte] at idx
    obtain ⟨v,rfl⟩ := splitGas k 2
    obtain ⟨a,d,ord,low,high,two⟩ := order checked (keep.trans lo) idx hi hj v
    have path := one.trans two
    by_cases le : i ≤ j
    · rw [ite_eq_left le] at ord
      have parsed : typeRange (args xs) = some (letter i,letter j,args (spaces zs)) := by
        rw [eq]
        simp [guard,(ordered hi hj).mpr le]
      have start := eaten.start
      rw [start] at ord budget
      obtain ⟨g,f,p,enough,done,fr,last⟩ := ord.take eaten.tail
        (dst := textpc%L.defRange) (gas := v) (textstep%L.defineDouble_56 a) (by omega)
      exact commit done eaten.tail.spaced edge
        ((fr.reg _ (by decide)).trans (low.trans (keep.trans lo)))
        ((fr.reg _ (by decide)).trans (high.trans idx)) le hj (by omega) parsed
        (next.trans eaten.next) (Nat.lt_trans eaten.less less) (path.trans last)
    · rw [ite_eq_right le] at ord
      have bad : typeRange (args xs) = none := by
        rw [eq]
        simp [guard,mt (ordered hi hj).mp le]
      exact .invalid bad (by unfold allowance at budget;omega) ord.live path
  · rw [ite_eq_right yes] at checked
    rw [badLetter tail align yes] at eq
    exact .invalid eq (by unfold allowance at budget;omega) checked.live one

theorem parse (h : At w env shadow r loc lines last xs textpc%L.defineDouble_4 s m)
    (tail : Tail r xs) (align : Aligned xs) (budget : allowance xs ≤ gas) :
    Parsed w env shadow r loc lines last xs gas m := by
  have fit : 2000200 ≤ gas := by unfold allowance at budget;omega
  obtain ⟨k,rfl⟩ := splitGas gas 3
  obtain ⟨t,b,checked,idx,step⟩ := first h k
  by_cases yes : alpha (head xs)
  · rw [ite_eq_left yes] at checked
    obtain ⟨ys,i,hi,byte,eaten,edge,read⟩ := goodLetter tail align yes
    rw [index_eq yes byte] at idx
    rw [eaten.start] at checked budget
    obtain ⟨g,a,d,enough,after,fr,call⟩ := checked.take eaten.tail
      (dst := textpc%L.defineDouble_20) (gas := k) (textstep%L.defineDouble_16 t) (by omega)
    obtain ⟨v,rfl⟩ := splitGas g 3
    obtain ⟨f,p,test,lo,hi',cmp⟩ := dash after v
    have path := step.trans (call.trans cmp)
    have index := (fr.reg .X3 (by decide)).trans idx
    by_cases hyphen : head (spaces ys) = 45
    · rw [ite_eq_left hyphen] at test
      have left := eaten.tail.spaced
      obtain ⟨zs,start⟩ := Control.Path.symbol left.toTokens hyphen
      change spaces ys = .char '-' :: zs at start
      rw [start] at left edge test enough
      have token := consumed left (by decide) (by decide) (by decide) (by decide)
      have read' := read
      rw [start,token.high] at read'
      have next := eaten.next
      have less := eaten.less
      rw [start] at next less
      obtain ⟨n,y,z,le,atEnd,keep,last⟩ := test.take token.tail
        (dst := textpc%L.defineDouble_36) (gas := v) (textstep%L.defineDouble_32 f) (by omega)
      exact endpoint atEnd token.tail.spaced (edge.punct (by decide)).spaces
        ((keep.reg _ (by decide)).trans (lo.trans index)) hi le (upper read' token.tail.toTokens)
        (next.trans token.next) (Nat.lt_trans token.less less) (path.trans last)
    · rw [ite_eq_right hyphen] at test
      exact commit test eaten.tail.spaced edge (lo.trans index) (hi'.trans index)
        (Nat.le_refl _) hi (by omega) (single read eaten.tail.spaced.toTokens hyphen)
        eaten.next eaten.less path
  · rw [ite_eq_right yes] at checked
    exact .invalid (by rw [typeRange,badLetter tail align yes];rfl) (by omega) checked.live step

end GWBasic.Proofs.Text.Defaults
