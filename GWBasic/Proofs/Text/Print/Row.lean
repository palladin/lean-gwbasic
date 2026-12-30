import GWBasic.Proofs.Text.Print.Bytes
import GWBasic.Proofs.Text.Terminal.ReadWidth
import GWBasic.Proofs.Text.Action

/-! The terminal counts BASIC characters. Occupying the final column and starting the next item at that margin are separate cases. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Control.Path (exec more)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg}
open Expression.Temps (At)
open High (HasByte)

variable {d e : MachineData} {p q : Word} {cs ds : List Char} {c : Char} {x : String}
open Spec.Session (perform)
open Terminal (Width)
variable {cols col len : Nat} {loc : Option Nat} {k : Action.Done Unit}


abbrev wraps (cols col len : Nat) : Bool := col > 0 && col != cols && col + len > cols

def margin (cols col len : Nat) :=
  if wraps cols col len || col == cols then 0 else col

def afterRow (cols col len : Nat) :=
  if len = 0 then col else (margin cols col len + len - 1) % cols + 1

def beforeRow (cols col len : Nat) : List UInt8 :=
  if len = 0 then [] else if wraps cols col len then [13,10] else []

theorem Width.range (h : Width d cols) : cols = 40 ∨ cols = 80 := by
  obtain ⟨_,_,⟨size,_⟩|⟨size,_⟩⟩ := h
  · exact .inr size
  exact size

theorem bounded (range : cols = 40 ∨ cols = 80) (bound : col ≤ 80) :
    afterRow cols col len ≤ 80 := by
  unfold afterRow
  split
  · exact bound
  exact Nat.le_trans (Nat.mod_lt _ (by omega)) (by omega)

theorem column {env : Spec.Environment} {st : Spec.State} (next : Action.Done Nat) :
    perform .terminal st loc env Spec.Action.column next = next env st st.column := rfl

theorem renderText (x : String) : encoded (x.map displayChar) = rendered x.toList := by
  rw [rendered,←String.toList_map,String.ofList_toList]

theorem row {env : Spec.Environment} (st : Spec.State) (x : String) :
    perform .terminal st loc env (Spec.Text.row cols x) k =
      output (beforeRow cols st.column x.length) (output (rendered x.toList)
        (k env {st with column := afterRow cols st.column x.length} ())) := by
  rw [Spec.Text.row]
  by_cases empty : x.isEmpty
  · rw [ite_eq_left empty]
    have : x = "" := by simpa using empty
    subst x
    rw [show rendered "".toList = [] by decide +kernel]
    rfl
  rw [ite_eq_right empty,Action.bind,column]
  have pos : x.length ≠ 0 := by simpa using empty
  dsimp only
  rw [←renderText]
  simp only [beforeRow,afterRow,pos,ite_false,margin,wraps]
  split <;> simp only [Action.bind,Action.write,Action.setColumn] <;> rfl

end GWBasic.Proofs.Text.Print
