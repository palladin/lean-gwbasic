import GWBasic.Proofs.Text.Assignment.Commit
import GWBasic.Proofs.Interactive.Assignment.Write

/-! Write the converted numeric value through the packed-value subroutine and resume the BASIC statement. -/

namespace GWBasic.Proofs.Text.Assignment

open Expression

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

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}

open Evaluation
open Spec (Symbol Binding)
open Spec.Action (allocate)
variable {sym : Symbol} {ix steps : List Nat} {tail : Code} {i : Nat}

open Expression.Symbols
open Spec (NumericType Value)
variable {other : Spec.Environment} {row : Binding} {older newer rows : List Binding}
  {j pos : Nat} {ty : NumericType} {letter : Fin 26} {value : Value}

open Entry (Writes)
open Entry.Flow.Assignment (name regs)
variable {x : String} {done : Action.Done Spec.Workspace}


open Entry.Packed renaming bytes → byteCount

verify_text L.storePacked .. L.storePacked_8

theorem number (h : Focus w env shadow r loc lines last n xs textpc%L.storePacked s m)
    (place : Place env sym ix pos) (endAt : args xs = []) (typed : Typed sym (.num value))
    (held : Holds s value) (addr : s.get .X2 = .ofNat 64 pos) (enough : 1400083 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (put w sym ix (.num value)) (continueAt loc lines (rest xs))) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 83
  obtain ⟨m₁,h₁,k₁,e₁⟩ := h.machine.step (textstep%L.storePacked s) (g+82)
  let a := s.put .X19 (s.get .X2)
  obtain ⟨m₂,h₂,k₂,e₂⟩ := h₁.step (textstep%L.storePacked_4 a) (g+81)
  let b := a.put .X30 (textpc%L.storePacked_8).toUInt64.toBitVec
  have fr : Frame s b regs := (Frame.refl.put (by decide)).put (by decide)
  have size := typed.length
  rw [payload,Entry.Packed.size,storageValue_kind] at size
  have boundary := place.bound h.active.saved
  have le : pos+byteCount value.kind ≤ 65536 := by omega
  have val : Holds b value := by
    exact held.frame (rs:=[.X19,.X30]) ((Frame.refl.put (by decide)).put (by decide))
  have ptr : b.get .X19 = .ofNat 64 pos := by simp [b,a,get_put,addr]
  obtain ⟨l,t,low,wr,_,path⟩ := Entry.Scan.Extended.Packed.writeValue val ptr le (g+1)
  have ret : CPU.returnPC b .X30 = textpc%L.storePacked_8 := by unfold CPU.returnPC;simp [b,get_put];try rfl
  rw [ret] at path
  obtain ⟨u,last,k,eq⟩ := scanned h₂ path
  obtain ⟨j,rfl⟩ := splitGas l 1
  obtain ⟨z,final,k₃,e₃⟩ := last.step (textstep%L.storePacked_8 t) j
  rw [e₁,e₂,eq,e₃]
  exact commit h place endAt typed ((wr.weaken (by decide : Entry.Packed.clobbered ⊆ regs)).before fr)
    final (k₁.trans (k₂.trans (k.trans k₃))) (by omega)

end GWBasic.Proofs.Text.Assignment
