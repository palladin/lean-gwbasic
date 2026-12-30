import GWBasic.Proofs.Text.Defaults.Active

/-! Loop invariant for setting the default type of every letter
in an inclusive range. X3 is the next index, X5 the final index. -/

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

open Control.Path
open Interactive.Entry (compared compared_ge get_compared)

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

end GWBasic.Proofs.Text.Defaults
