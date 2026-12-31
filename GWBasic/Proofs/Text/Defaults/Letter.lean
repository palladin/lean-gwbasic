import GWBasic.Proofs.Text.Defaults.Active
import GWBasic.Proofs.Text.Expression.Punctuation
import GWBasic.Proofs.Text.Listing.Read

namespace GWBasic.Proofs.Text.Defaults

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState)
open Interactive.Entry.Flow (head splitArgs split_spaces)
open Statement (Fragment)
open Control (Tail)
open Spec (Code spaces)
open Record (unpack)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat} {r : Fragment} {xs ys : Code}
  {last : Nat}

/-! Loop invariant for setting the default type of every letter
in an inclusive range. X3 is the next index, X5 the final index. -/

section
open Control.Path
open Interactive.Entry (compared compared_ge)

verify_text L.defRange .. L.defRange_4
verify_text L.defLetter_4 .. L.defLetter_24

variable {i j : Nat}

structure Iter (s : CPU.State) (i j : Nat) : Prop where
  base : s.get .X19 = 912
  val : s.get .X0 = 8
  idx : s.get .X3 = .ofNat 64 i
  high : s.get .X5 = .ofNat 64 j

def next (i j : Nat) : Int64 := if i+1 ≤ j then textpc%L.defLetter else textpc%L.defLetter_16

theorem advance (it : Iter s i j) (hi : i < 26) (hj : j < 26) :
    ∃ t, Frame s t [.X3] ∧ Iter t (i+1) j ∧
      exec 3 textpc%L.defLetter_4 s = exec 0 (next i j) t := by
  let a := s.put .X3 (s.get .X3 + 1)
  let t := compared a .X5 (a.get .X3)
  have fr : Frame s t [.X3] := (Frame.refl.put (by decide)).cmp
  have idx : a.get .X3 = .ofNat 64 (i+1) := by
    unfold a
    rw [get_put,ite_eq_left rfl,it.idx,BitVec.ofNat_add]
    rfl
  have cmp : t.ge = true ↔ i+1 ≤ j := by
    unfold t
    rw [compared_ge,decide_eq_true_eq,idx,show a.get .X5 = .ofNat 64 j from
      (fr.reg _ (by decide)).trans it.high,BitVec.le_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  refine ⟨t,fr,⟨(fr.reg _ (by decide)).trans it.base,(fr.reg _ (by decide)).trans it.val,
    idx,(fr.reg _ (by decide)).trans it.high⟩,?_⟩
  rw [more (textstep%L.defLetter_4 s),more (textstep%L.defLetter_8 a),BitVec.shiftLeft_zero,
    more (textstep%L.defLetter_12 t),next]
  by_cases test : i+1 ≤ j
  · rw [ite_eq_left (cmp.mpr test),ite_eq_left test]
  · rw [ite_eq_right (mt cmp.mp test),ite_eq_right test]

theorem loopStep (h : At w env shadow r loc lines last xs textpc%L.defLetter s m)
    (tail : Tail r xs) (it : Iter s i j) (hi : i < 26) (hj : j < 26) (gas : Nat) :
    ∃ t u, At w (update env i) shadow r loc lines last xs (next i j) t u ∧ Iter t (i+1) j ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,after,one⟩ := h.store tail hi it.base it.idx it.val (gas+3)
  have nextIt : Iter (write s i) i j := ⟨it.base,it.val,it.idx,it.high⟩
  obtain ⟨t,fr,step,path⟩ := advance nextIt hi hj
  obtain ⟨u,last,endLoop⟩ := reach after.live fr path gas
  exact ⟨t,u,⟨last,after.src.keep fr,Control.Reference.keep after.cur fr⟩,step,one.trans endLoop⟩

def fill (env : Runtime) (i count : Nat) :=
  {env with doubles := (List.range' (65+i) count).foldl addLetter env.doubles}

theorem loop (h : At w env shadow r loc lines last xs textpc%L.defLetter s m)
    (tail : Tail r xs) (it : Iter s i j) (hj : j < 26) (n : Nat) (len : i+n = j) (gas : Nat) :
    ∃ t u, At w (fill env i (n+1)) shadow r loc lines last xs textpc%L.defLetter_16 t u ∧
      Console.cycle .terminal (gas+(n+1)*4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  induction n generalizing i env s m with
  | zero =>
    obtain ⟨t,u,atEnd,_,same⟩ := loopStep h tail it (by omega) hj gas
    rw [next,ite_eq_right (by omega)] at atEnd
    exact ⟨t,u,atEnd,same⟩
  | succ n ih =>
    obtain ⟨t,u,more,nextIt,one⟩ := loopStep h tail it (by omega) hj (gas+(n+1)*4)
    rw [next,ite_eq_left (by omega)] at more
    obtain ⟨v,b,last,same⟩ := ih more nextIt (by omega)
    rw [show gas + (n+1+1)*4 = gas+(n+1)*4+4 by omega]
    exact ⟨v,b,last,one.trans same⟩

end

/-! Enter the byte loop with the inclusive bounds decoded from the command. -/

section
open Control.Path

variable {i j need : Nat}

def letter (i : Nat) := Char.ofNat (65+i)

theorem code (hi : i < 26) : (letter i).toNat = 65+i := by
  have every : ∀ i : Fin 26, (letter i).toNat = 65+i.val := by decide +kernel
  exact every ⟨i,hi⟩

abbrev setRange (env : Runtime) (a b : Char) :=
  {env with toEnvironment := Spec.Session.setDoubles env a b}

theorem fill_eq (le : i ≤ j) (hj : j < 26) :
    fill env i (j-i+1) = setRange env (letter i) (letter j) := by
  unfold setRange Spec.Session.setDoubles
  rw [code (by omega),code hj,show 65+j+1-(65+i) = j-i+1 by omega]
  rfl

theorem runRange (h : At w env shadow r loc lines last xs textpc%L.defRange s m)
    (tail : Tail r xs) (idx : s.get .X3 = .ofNat 64 i) (high : s.get .X5 = .ofNat 64 j)
    (le : i ≤ j) (hj : j < 26) (budget : need+106 ≤ gas) :
    ∃ k t u, need ≤ k ∧
      At w (setRange env (letter i) (letter j)) shadow r loc lines last xs
        textpc%L.defLetter_16 t u ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal k (.running none u) := by
  obtain ⟨k,rfl⟩ := splitGas gas ((j-i+1)*4+2)
  let a := s.put .X19 (s.get .X25 + 912)
  let t := a.put .X0 8
  have fr : Frame s t [.X19,.X0] := (Frame.refl.put (by decide)).put (by decide)
  have path : exec 2 textpc%L.defRange s = exec 0 textpc%L.defLetter t := by
    rw [more (textstep%L.defRange s),more (textstep%L.defRange_4 a)]
  have it : Iter t i j := by
    refine ⟨?_,?_,(fr.reg _ (by decide)).trans idx,(fr.reg _ (by decide)).trans high⟩
    · have zero : s.get .X25 = 0 := h.live.here.rep.safe.base
      simp [t,a,get_put,zero]
    · simp [t,get_put]
  obtain ⟨b,now,same⟩ := reach h.live fr path (k+(j-i+1)*4)
  have entry : At w env shadow r loc lines last xs textpc%L.defLetter t b :=
    ⟨now,h.src.keep fr,Control.Reference.keep h.cur fr⟩
  obtain ⟨v,u,done,eq⟩ := loop entry tail it hj (j-i) (by omega) k
  rw [fill_eq le hj] at done
  rw [←Nat.add_assoc,same,eq]
  exact ⟨k,v,u,by omega,done,rfl⟩

end

/-! Relate the first source letter to the unsigned range test in DEFDBL.
In particular, LEN is reserved even though its spelling starts with L. -/

open Screen (Aligned Edge)
open Spec.Session (typeLetter)
open Interactive.Entry.Flow (split_cons head_cons)

variable {i j : Nat} {b : UInt8} {c : Char}

abbrev alpha (b : UInt8) := 65 ≤ b.toNat ∧ b.toNat ≤ 90

abbrev args (xs : Code) := (splitArgs (unpack xs)).1
abbrev rest (xs : Code) := (splitArgs (unpack xs)).2

theorem badName {ts : Code} (h : Spec.textKeywords.contains (Spec.identifier ts).1) :
    typeLetter ts = none := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    cases t with
    | char d => rw [typeLetter];simp only [h,Bool.not_true,Bool.and_false];rfl
    | _ => rfl

theorem badLetter (tail : Tail r xs) (align : Aligned xs) (bad : ¬ alpha (head xs)) :
    typeLetter (args xs) = none := by
  cases xs with
  | nil => rfl
  | cons t xs =>
    cases t with
    | char c =>
      by_cases small : c.toNat ≤ 126
      · have plain : unpack (.char c :: xs) = .char c :: unpack xs := by
          simp [unpack,Record.unpackToken,Record.expandByte,small]
        have shape := tail.shape
        rw [plain] at shape
        have upper := shape.char rfl
        have no : c.isAlpha = false := by
          have all : ∀ b : UInt8, (Char.ofNat b.toNat).isLower = false →
              ¬alpha b → (Char.ofNat b.toNat).isAlpha = false := by decide +kernel
          specialize all c.toNat.toUInt8
          rw [Statement.char_code tail.ok] at all
          rw [head_cons] at bad
          exact all upper bad
        rw [args,plain,splitArgs,Spec.Parser.splitStatement.split]
        dsimp only
        split
        · rfl
        · split
          · rfl
          · rw [typeLetter];simp only [no,Bool.false_and];rfl
      · obtain ⟨eq,h⟩ := Expression.marker_name tail.toTokens align (by omega)
        apply badName
        change Spec.textKeywords.contains (Screen.named _).1
        rw [eq]
        exact h
    | _ => rfl

structure Consumed (r : Fragment) (c : Char) (xs ys : Code) : Prop where
  start : xs = .char c :: ys
  tail : Tail r ys
  high : args xs = .char c :: args ys
  next : rest xs = rest (spaces ys)

theorem consumed (a : Tail r (.char c :: ys)) (small : c.toNat ≤ 126)
    (col : c ≠ ':') (com : c ≠ '\'') (qt : c ≠ '"') : Consumed r c (.char c :: ys) ys := by
  have one : unpack (.char c :: ys) = .char c :: unpack ys := by
    simp [unpack,Record.unpackToken,Record.expandByte,small]
  have shape := a.shape
  rw [one] at shape
  have h := shape.step
  simp [Interactive.Entry.Flow.Lexical.stepMode,qt,com] at h
  have split := split_cons (x := .char c) (unpack ys) (by simpa) (by simpa) (by simpa)
  exact ⟨rfl,a.drop h,by rw [args,one,split],
    by rw [rest,one,split,rest,←a.toTokens.tail.source,split_spaces]⟩

theorem goodLetter (tail : Tail r xs) (align : Aligned xs) (yes : alpha (head xs)) :
    ∃ ys i, i < 26 ∧ (head xs).toNat = 65+i ∧ Consumed r (letter i) xs ys ∧
      Edge (spaces ys) ∧ typeLetter (args xs) = some (letter i,args (spaces ys)) := by
  let i := (head xs).toNat - 65
  unfold alpha at yes
  have hi : i < 26 := by unfold i;omega
  have byte : (head xs).toNat = 65+i := by unfold i;omega
  obtain ⟨ys,e⟩ := Control.Path.symbol tail.toTokens (b := head xs) rfl (by omega) (by omega)
  rw [byte] at e
  change xs = .char (letter i) :: ys at e
  refine ⟨ys,i,hi,byte,?_⟩
  generalize i = j at e hi ⊢
  subst xs
  have all : ∀ j : Fin 26, (letter j.val).isAlpha ∧ (letter j.val) ≠ ':' ∧
      (letter j.val) ≠ '\'' ∧ (letter j.val) ≠ '"' := by decide +kernel
  obtain ⟨isA,col,com,qt⟩ := all ⟨j,hi⟩
  have small : (letter j).toNat ≤ 126 := by rw [code hi];omega
  have eaten := consumed tail small col com qt
  have no := Expression.ordinary align small
  change ¬Spec.textKeywords.contains (Spec.identifier (args _)).1 = true at no
  refine ⟨eaten,align.letter isA small,?_⟩
  rw [eaten.high] at no ⊢
  have next : args (spaces ys) = spaces (args ys) := by
    rw [args,←eaten.tail.source,split_spaces]
  rw [next,typeLetter]
  simp only [isA,Bool.eq_false_iff.mpr no]
  rfl

end GWBasic.Proofs.Text.Defaults
