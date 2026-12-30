import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Continue

/-! Induction on the remaining exponent bits accounts for all taken and skipped products and every early exit. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code Value)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {op : Infix} {left right : Datum}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


open Spec (Evaluation)
open Spec.MBF (magnitude)
open Calls (Slot Space)
open Spec.Power
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended renaming more → scanStep, exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic (Outcome regs)
variable {p count bits : Nat} {base acc : Spec.Power.Binary} {rs : List XReg}
variable {ans : Evaluation Value} {neg : Bool} {cost : Nat}
open Spec.MBF (Magnitude)
variable {v : Magnitude}
open Interactive.Entry.Scan.Extended.Conversion (Site)
open Interactive.Entry.Scan.Extended.Conversion renaming callRegs → convScratch
open Interactive.Entry.Arithmetic (Other)

namespace Integer

open Spec.MBF.Product (guardBits normalize multiply)
open Entry.Arithmetic.Multiply (guardNormal)
open Entry (compared_lt get_tested tested_eq)

variable {ep : Int64} {z : Value} {pair : Value × Bool} {num e : Nat} {power : Int}


theorem advance (loop : Loop P i) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.skipProduct s m)
    (state : State s x power (i+1)) (lo : i < 16) (held : Holds s y) (single : y.kind = .single)
    (enough : budget st xs+610+112*i ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated (integer.go x power i y)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have p := steps% L.skipProduct .. L.skipProduct_4 from s
  rw [state.bits,nextBits power lo] at p
  let t := s.put .X16 (bitsOf power i)
  have f : Frame s t [.X16] := Frame.refl.put (by decide)
  have st' : State t x power i :=
    ⟨state.single,by rw [f.reg _ (by decide),state.mant],(f.reg _ (by decide)).trans state.expo,
     (f.reg _ (by decide)).trans state.both,by simp [t,get_put],(f.reg _ (by decide)).trans state.width⟩
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨g,u,le,hu,upper,eq⟩ := h.machine.walk p j
  rw [eq]
  exact loop pending k (h.move f hu upper) st' (by omega) single
    (Entry.Scan.Extended.Arithmetic.number (p := .single) (held.frame f) single).1
    (fun _ => (held.frame f).1) (by omega) cont

theorem select (repair : Correction P) (loop : Loop P i) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.integerBit_24 s m)
    (state : State s x power (i+1)) (lo : i < 16) (held : Holds s y) (single : y.kind = .single)
    (pos : y.negative = false) (enough : budget st xs+665+112*i ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (evaluated (afterSquare x power i y)) k) (Console.cycle .terminal gas (.running none m)) := by
  have p := steps% L.integerBit_24 .. L.integerBit_28 from s
  simp only [compared_lt,state.bits,Bool.not_eq_true',decide_eq_false_iff_not,highBit power lo] at p
  have f : Frame s (compared s .X16 0) [] := Frame.refl.cmp
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨g,u,le,hu,upper,eq⟩ := h.machine.walk p j
  rw [eq,afterSquare]
  split
  · rename_i bit
    rw [ite_eq_right (fun k => k bit)] at hu
    have num := (Entry.Scan.Extended.Arithmetic.number (p := .single) held single).1
    have path := multiplyBase hu (state.keep f) single (num.frame f) pos (gas := g)
      (need := budget st xs + 610 + 112*i) (by omega)
    apply resume repair pending k (h.move f hu upper) (state.keep f) path (by omega) cont
    intro t u z g h' st' val kind _ le'
    exact advance loop pending k h' st' lo val kind le' cont
  · rename_i off
    rw [ite_eq_left off] at hu
    exact advance loop pending k (h.move f hu upper) (state.keep f) lo (held.frame f) single (by omega) cont

theorem loop (repair : Correction P) (i : Nat) : Loop P i := by
  induction i with
  | zero =>
    intro w shadow env r loc lines last dst st n xs s m gas x y power pending k h state _ single num sg enough cont
    exact stop repair pending k h state single num (sg rfl) (by omega) cont
  | succ i ih =>
    intro w shadow env r loc lines last dst st n xs s m gas x y power pending k h state lo single num _ enough cont
    rw [step]
    have path := squaring h.machine state lo single num (need := budget st xs+665+112*i) (gas := gas) (by omega)
    apply resume repair pending k h state path (by omega) cont
    intro t u z g h' st' val kind pos le
    exact select repair ih pending k h' st' lo val kind (pos rfl) le cont

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
