import GWBasic.Proofs.Text.Loop.Classify

/-! X6 counts unmatched nested FORs. X5 records whether a comma would close another loop. -/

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


inductive Decision
  | hit
  | follow (depth : Nat) (list : Bool)

def choose (depth : Nat) : Visit → Decision
  | .nest => .follow (depth+1) false
  | .skip l => .follow depth l
  | .close => match depth with
    | 0 => .hit
    | n+1 => .follow n true

def Decision.target : Decision → Int64
  | .hit => textpc%L.matchingNext
  | .follow .. => textpc%L.scanLoop

def Decision.regs (s : CPU.State) : Decision → Prop
  | .hit => True
  | .follow n l => s.get .X6 = .ofNat 64 n ∧ s.get .X5 = flag l

theorem decideStep (val : s.get .X6 = .ofNat 64 depth) (small : depth ≤ 65536)
    (state : s.get .X5 = flag list) (x : Token) :
    ∃ t, Path 5 (visitPC list (visit x list)) s (choose depth (visit x list)).target t ∧
      Frame s t [.X5,.X6] ∧ (choose depth (visit x list)).regs t := by
  rw [visit]
  split
  · have step := steps% L.nestedFor .. L.resetList_4 from s
    refine ⟨_,step.extend (by decide),?_,?_,?_⟩
    · keep_registers
    · simp [get_put,val,BitVec.ofNat_add]
    simp [get_put,flag]
  split
  · have step := steps% L.foundNext .. L.foundNext_4 from s
    cases depth with
    | zero =>
      rw [ite_eq_left (by simp [compared_eq,val])] at step
      exact ⟨_,step.extend (by decide),Frame.refl.cmp,trivial⟩
    | succ n =>
      have nz : s.get .X6 ≠ 0 := by
        rw [val,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        change n+1 ≠ 0
        omega
      rw [ite_eq_right (by simp [compared_eq];exact nz)] at step
      have all := step.add (steps% L.foundNext_8 .. L.foundNext_16 from (compared s .X6 0))
      refine ⟨_,all,?_,?_,?_⟩
      · keep_registers
      · simp [get_put,get_compared,val,BitVec.ofNat_add,BitVec.add_sub_cancel]
      simp [get_put,flag]
  cases list with
  | false => exact ⟨s,.refl,.refl,val,state⟩
  | true =>
    cases stopList x with
    | false => exact ⟨s,.refl,.refl,val,state⟩
    | true =>
      have step := steps% L.resetList .. L.resetList_4 from s
      exact ⟨_,step.extend (by decide),Frame.refl.put (by decide),by simp [get_put,val],by simp [get_put,flag]⟩

end GWBasic.Proofs.Text.Loop
