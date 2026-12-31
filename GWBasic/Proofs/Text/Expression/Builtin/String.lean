import GWBasic.Proofs.Text.Expression.Builtin.Unary

/-! Prove the shared type test and string-slot address calculation for functions taking a string. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame located splitGas)
open Kraken.AArch64 (MachineState)
open Interactive.Entry.Flow (head)
open Statement (Fragment body)
open Control (Correction)
open Spec (Code Datum)
open Temps (At)
open Spec.Session (perform)
open Control.Reference (keep)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs : Code} {P : Invariant} {last : Nat} {n need : Nat} {v : Datum} {pending : Spec.Pending}
  {st : Stack} {b : UInt8}

namespace Builtin

variable {next : Int64} {f : Fn} {c : Context st dst f} {target : Int64} {done : Action.Done Datum}
  {x : String} {i : Word}

def StringBody (P : Invariant) (f : Fn) (pc : Int64) : Prop :=
  ∀ {w shadow env r loc lines last target dst st n xs s m x i gas}
    (c : Context st dst f) (pending : Spec.Pending) (done : Action.Done Datum),
    Top w env shadow r loc lines last target c.stack n xs pc s m →
    StringAt m.data i x → s.get .X17 = address i → head xs = 41 → budget st xs + f.reserve + 569 ≤ gas →
    Result P w shadow r loc lines last c xs pending done →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.unary f.name (.str x)) done) (Console.cycle .terminal gas (.running none m))

def TakesString (f : Fn) := f = .asc ∨ f = .len ∨ f = .val

theorem string (repair : Correction P) (need : TakesString f)
    (bl : ∀ s, Block.atInstruction (site f) s = .ok (.internal,located textpc%L.stringPointer
      (s.put .X30 next.toUInt64.toBitVec))) (body : StringBody P f next)
    (plain : site f ≠ ImageIndex.pollPC := by decide +kernel) : Unary P f := by
  intro w shadow env r loc lines last target dst st n xs s m v gas c pending done h val close enough cont
  obtain ⟨j,rfl⟩ := splitGas gas 6
  obtain ⟨t,b,fr,lr,run,kb,eq⟩ := Pointer.call h.active (bl s) (j+3) plain
  rw [eq]
  cases val.result with
  | num held =>
    have bad : ¬(s.get .X15 == 1) = true := by
      rw [held.width_eq]
      cases Spec.Value.kind _ <;> decide
    rw [ite_eq_right bad] at run
    have err := run.fail (P := P) repair .typeMismatch pending
      (gas := j+3) (by unfold budget at enough;omega)
    rcases need with rfl|rfl|rfl <;> exact err
  | str tag slot =>
    rw [tag,ite_eq_left (by decide)] at run
    obtain ⟨z,u,fz,last',ptr,ku,eq'⟩ := Pointer.compute run lr j
    rw [eq']
    have all : Frame s z Pointer.changes := (fr.weaken (by decide)).trans (fz.weaken (by decide))
    have high := kb.trans ku
    have after : At n next z u := ⟨last'.here.rep,h.machine.area.upper high⟩
    rw [fr.reg _ (by decide)] at ptr
    exact body c pending done (h.move all after high) (slot.keep high) ptr close (by omega) cont

end Builtin
end GWBasic.Proofs.Text.Expression
