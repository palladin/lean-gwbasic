import GWBasic.Proofs.Text.Loop.Lookup
import GWBasic.Proofs.Interactive.Loop.Leave

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active SourceAt)
open Entry (Frame splitGas)
open Entry.Flow (packed)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base tagOf Parameters)
open Statement (Cursor Fragment)
open Expression (Input)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {dst : Int64} {r : Fragment} {xs : Code}
  {i : Fin 26} {kind : NumericType} {fs : List Spec.Frame} {c : Counter} {P : Invariant}

/-! The address test in seekLoop skips a frame exactly when its NEXT cursor differs from the current one. -/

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

/-! Each failed match consumes one frame. A successful match can also continue at a comma and search the remaining stack. -/

open Entry.Flow.Loop (arguments add post evaluation)

variable {old : List Spec.Frame} {pending : Spec.Pending}

def cost (fs : List Spec.Frame) := 3000000 + 100000 * fs.length

def Seek (P : Invariant) (fs : List Spec.Frame) : Prop :=
  ∀ {w env shadow loc lines r stop xs s m gas} (pending : Spec.Pending) (old : List Spec.Frame),
    Active w env shadow loc lines textpc%L.seekLoop s m → env.stack = fs →
    SourceAt w shadow r s loc lines stop → Input r xs → Cursor stop (packed xs) s →
    cost fs ≤ gas →
    Matches (Related P) (lift env (Spec.iterate.loop .terminal fs ⟨loc,unpack xs,lines⟩
      {env.state w pending with stack:=old}))
      (Console.cycle .terminal gas (.running none m))

def Matched (P : Invariant) : Prop :=
  ∀ {fs}, Seek P fs →
  ∀ {w env shadow loc lines r stop xs s m gas c i kind} (pending : Spec.Pending),
    Active w env shadow loc lines textpc%L.nextCounter s m → env.stack = .loop c::fs →
    SourceAt w shadow r s loc lines stop → Input r xs → Cursor stop (packed xs) s →
    s.get .X8 = .ofNat 64 (base fs.length) → s.get .X2 = CPU.widen (tagOf i kind) →
    Parameters c s (base fs.length) i kind → MatchName c xs → cost fs + 90000 ≤ gas →
    Matches (Related P) (lift env (Spec.evaluate .terminal (env.state w pending) loc
      (add (env.state w pending) c) (post ⟨loc,unpack xs,lines⟩ (arguments (unpack xs)) c fs)))
      (Console.cycle .terminal gas (.running none m))

theorem wrongFrame (h : Active w env shadow loc lines textpc%L.noFor s m)
    (pending : Spec.Pending) (old : List Spec.Frame) (enough : 211 ≤ gas) :
    Matches (Related P) (lift env (Spec.report .terminal {env.state w pending with stack:=old}
      loc .nextWithoutFor)) (Console.cycle .terminal gas (.running none m)) :=
  Control.Stack.nextWithoutFor.reportAt (d:=.nextWithoutFor) (env.state w pending)
    (.inl (by decide)) h.toLive h.atLocation env.bound h.column enough

open Entry.Flow.Loop.Extended hiding Cursor exec more in
private theorem searchLoop (matched : Matched P) (ih : Seek P fs)
    (pending : Spec.Pending) (old : List Spec.Frame)
    (h : Active w env shadow loc lines textpc%L.seekLoop_28 s m) (stack : env.stack = .loop c::fs)
    (src : SourceAt w shadow r s loc lines stop) (input : Input r xs) (cur : Cursor stop (packed xs) s)
    (ptr : s.get .X8 = .ofNat 64 (base fs.length))
    (tag : s.get .X2 = CPU.widen (s.read (.ofNat 64 (base fs.length))))
    (enough : cost fs + 90009 ≤ gas) :
    Matches (Related P) (lift env (Spec.iterate.loop .terminal (.loop c::fs) ⟨loc,unpack xs,lines⟩
      {env.state w pending with stack:=old})) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 9
  obtain ⟨a,y,i,k,fa,atA,baseA,slot,params,name,eq⟩ := compareExit h stack src input cur ptr tag g
  rw [eq,Spec.iterate.loop]
  by_cases diff : different c loc xs
  · rw [ite_eq_left diff] at atA
    unfold different at diff
    rw [ite_eq_left diff]
    obtain ⟨l,rfl⟩ := splitGas g 6
    obtain ⟨t,u,atT,site,next,step⟩ := pop atA stack baseA (src.keep fa) input.suffix (keep cur fa)
      (dst:=textpc%L.seekLoop_68) (textstep%L.seekLoop_64 _) l
    obtain ⟨n,rfl⟩ := splitGas l 1
    obtain ⟨v,last,run⟩ := reach atT (rs:=[]) .refl (more (textstep%L.seekLoop_68 t) (gas:=0)) n
    rw [step,run]
    exact ih (env:={env with stack:=fs}) pending old last rfl site input next (by omega)
  rw [ite_eq_right diff] at atA
  unfold different at diff
  rw [ite_eq_right diff]
  let p : Spec.Cursor := ⟨loc,unpack xs,lines⟩
  let st := env.state w pending
  change Matches _ (lift env (Spec.evaluate .terminal {st with stack:=old} p.line (add st c)
    (post p (arguments p.body) c fs))) _
  rw [evaluation]
  exact matched ih pending atA stack (src.keep fa) input (keep cur fa) baseA slot params
    (name (Bool.eq_false_iff.mpr diff)) (by omega)

theorem search (matched : Matched P) (frames : List Spec.Frame) : Seek P frames := by
  induction frames with
  | nil =>
    intro w env shadow loc lines r stop xs s m gas pending old h stack src input cur enough
    unfold cost at enough
    obtain ⟨k,rfl⟩ := splitGas gas 8
    obtain ⟨_,_,atError,path⟩ := Control.Stack.seek.empty h stack k
    rw [path,Spec.iterate.loop]
    exact wrongFrame atError pending old (by omega)
  | cons f fs ih =>
    intro w env shadow loc lines r stop xs s m gas pending old h stack src input cur enough
    unfold cost at enough
    obtain ⟨k,rfl⟩ := splitGas gas 12
    obtain ⟨_,_,fr,ready,ptr,tag,path⟩ := top h stack k
    rw [path]
    rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc] at enough
    have bound : cost fs + 90009 ≤ k := by
      change cost fs + 100000 ≤ k+12 at enough
      omega
    cases f with
    | sub =>
      rw [Spec.iterate.loop]
      exact wrongFrame ready pending old (by omega)
    | loop =>
      exact searchLoop matched ih pending old ready stack (src.keep fr) input (keep cur fr) ptr tag
        bound

end GWBasic.Proofs.Text.Loop
