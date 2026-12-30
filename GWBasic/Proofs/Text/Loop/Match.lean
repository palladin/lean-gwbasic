import GWBasic.Proofs.Text.Loop.Lookup

/-! The address test in seekLoop skips a frame exactly when its NEXT cursor differs from the current one. -/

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

def different (c : Counter) (loc : Option Nat) (xs : Code) :=
  c.exit.line != loc || c.exit.body != unpack xs

def MatchName (c : Counter) (xs : Code) :=
  ∀ v tail, Spec.variable? (unpack xs) = some (v,tail) → v = c.name

theorem compareExit (h : Active w env shadow loc lines textpc%L.seekLoop_28 s m)
    (stack : env.stack = .loop c::fs) (src : SourceAt w shadow r s loc lines stop)
    (input : Input r xs) (cur : Cursor stop (packed xs) s)
    (ptr : s.get .X8 = .ofNat 64 (base fs.length))
    (tag : s.get .X2 = CPU.widen (s.read (.ofNat 64 (base fs.length)))) (gas : Nat) :
    ∃ t u i kind, Frame s t [.X0,.X3,.X27] ∧
      Active w env shadow loc lines (if different c loc xs then textpc%L.seekLoop_64 else textpc%L.nextCounter) t u ∧
      t.get .X8 = .ofNat 64 (base fs.length) ∧ t.get .X2 = CPU.widen (tagOf i kind) ∧
      Parameters c t (base fs.length) i kind ∧ (different c loc xs = false → MatchName c xs) ∧
      Console.cycle .terminal (gas+9) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨fit,_,i,kind,q,last,j,key,params,_,body,site,mem,check⟩ := counter h stack
  obtain ⟨_,here,_⟩ := Control.Stack.siteOf src
  have eq := samePosition (env:=env) h.toLive here site input.suffix (show List.IsSuffix q.encoded.body q.encoded.body from ⟨[],rfl⟩)
  rw [q.inverse,body] at eq
  have hi := (Control.Stack.buffer (env:=env) h.toLive site (show List.IsSuffix q.encoded.body q.encoded.body from ⟨[],rfl⟩)).2.1
  obtain ⟨t,path,fr⟩ := Entry.Flow.Loop.Extended.position ptr (by omega)
    (by unfold positionOf;omega) mem cur 0
  have test : different c loc xs = false ↔ positionOf stop xs = positionOf last q.encoded.body := by
    rw [eq]
    simp only [different,Bool.or_eq_false_iff,bne_eq_false_iff_eq]
    exact and_congr eq_comm eq_comm
  have target : (if positionOf stop xs = positionOf last q.encoded.body then (textpc%L.nextCounter : Int64)
        else textpc%L.seekLoop_64) =
      (if different c loc xs then textpc%L.seekLoop_64 else textpc%L.nextCounter) := by
    by_cases hit : different c loc xs = false
    · rw [ite_eq_left (test.mp hit),hit];rfl
    rw [ite_eq_right (mt test.mpr hit),show different c loc xs = true by simpa using hit];rfl
  rw [target] at path
  obtain ⟨u,last,run⟩ := reach h fr path gas
  refine ⟨t,u,i,kind,fr,last,(fr.reg _ (by decide)).trans ptr,?_,?_,?_,run⟩
  · rw [fr.reg _ (by decide),tag,key]
  · exact ⟨params.name,params.narrow,params.boundKind,params.stepKind,params.width.same fr.mem,
      params.bound.same fr.mem,params.sign.same fr.mem,params.stride.same fr.mem⟩
  · intro no
    unfold MatchName
    rw [(eq.mp (test.mp no)).2]
    exact check

end GWBasic.Proofs.Text.Loop
