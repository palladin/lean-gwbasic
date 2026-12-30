import GWBasic.Proofs.Text.Loop.ScanCases

/-! FOR and NEXT are recognized at every depth. Only a live NEXT list requires testing for punctuation. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Live SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base count tagOf Parameters word)
open Entry.Store.Extended (CodeOK)
open Statement (Cursor Fragment delimiter)
open Expression (Input)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code Token spaces Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8}
  {fs : List Spec.Frame} {c : Counter} {P : Invariant}
open Entry (Writes)
open Entry.Flow.Loop (Data At arguments room span markRegs)
open Entry.Flow.Loop renaming counter → makeCounter
open Control.Stack (siteOf)
open Spec (Header)
open Expression (Path extendStep)
variable {p exit : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending}
open Control.Stack (Loose Plain alignedShape)
open Screen (Aligned)
open Spec (scanNext findNext)
open Entry.Flow (space_free)
variable {x : Token} {list : Bool} {depth : Nat}
open Entry.Flow.Loop.Search (stopList flag)
open Entry.Store.Extended (tag tag_ok)
open Entry.Test (Case Checks)
open Entry.Scan (byte_eq)


def visitPC (list : Bool) : Visit → Int64
  | .nest => textpc%L.nestedFor
  | .close => textpc%L.foundNext
  | .skip next => if list && !next then textpc%L.resetList else textpc%L.scanLoop

theorem classify (a : Tokens (x::xs)) (cur : Cursor stop (packed (x::xs)) s)
    (state : s.get .X5 = flag list) :
    ∃ t, Frame s t [] ∧ Path 21 textpc%L.findNext s (visitPC list (visit x list)) t := by
  obtain ⟨u,fu,first⟩ := Path.test firstChain s
  rw [show s.get .X1 = CPU.widen (head (x::xs)) from cur.head,firstSelect a] at first
  rw [visit]
  by_cases nested : x = .keyword .forLoop
  · simp only [beq_iff_eq,nested,ite_true] at first ⊢
    exact ⟨u,fu,first.extend (by decide)⟩
  by_cases next : x = .keyword .nextLoop
  · simp only [beq_iff_eq,next,ite_true,Bool.or_eq_true,true_or] at first ⊢
    exact ⟨u,fu,first.extend (by decide)⟩
  simp only [beq_iff_eq,nested,next,ite_false,Bool.or_eq_true,false_or] at first ⊢
  let b := compared u .X5 0
  have fb : Frame s b [] := fu.cmp
  have second := steps% L.findNext_24 .. L.findNext_28 from u
  cases list with
  | false =>
    rw [ite_eq_left (by simp [compared_eq,fu.reg .X5 (by decide),state,flag])] at second
    simp only [Bool.false_and,Bool.false_eq_true,ite_false]
    exact ⟨b,fb,(first.add second).extend (by decide)⟩
  | true =>
    rw [ite_eq_right (by simp [compared_eq,fu.reg .X5 (by decide),state,flag])] at second
    obtain ⟨t,ft,third⟩ := Path.test listChain b
    rw [fb.reg .X1 (by decide),show s.get .X1 = CPU.widen (head (x::xs)) from cur.head,
      listSelect a] at third
    have path := (first.add second).add third
    have fr := fb.trans ft
    simp only [Bool.true_and,beq_iff_eq] at path ⊢
    by_cases comma : x = .char ','
    · rw [ite_eq_left comma] at path ⊢
      exact ⟨t,fr,path.extend (by decide)⟩
    rw [ite_eq_right comma] at path ⊢
    cases cond : stopList x <;> rw [cond] at path
    · rw [ite_eq_right (by decide)] at path
      exact ⟨t,fr,extendStep path (textstep%L.findNext_80 _)⟩
    rw [ite_eq_left rfl] at path
    exact ⟨t,fr,path.extend (by decide)⟩

end GWBasic.Proofs.Text.Loop
