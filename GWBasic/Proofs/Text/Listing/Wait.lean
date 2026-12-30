import GWBasic.Proofs.Text.Control.Stored

/-! The two possible replies at a LIST poll. The program cursor and
range stay in the machine. The specification holds the selected rows. -/

namespace GWBasic.Proofs.Text.Control

open AArch64 Interactive
open Kraken.AArch64 (MachineState)

inductive LocationAt (s : CPU.State) : Option Nat → Prop where
  | direct (mode : s.get .X24 = 0) : LocationAt s none
  | stored {n} (mode : s.get .X24 = 1) (num : s.get .X12 = .ofNat 64 n) (small : n ≤ 65529) :
      LocationAt s (some n)

namespace Listing

def rows (post : List Row) (last : Nat) : List Spec.Line :=
  (post.map Row.source).takeWhile (·.number ≤ last)

def waiting (w : Spec.Workspace) (env : Runtime) (loc : Option Nat)
    (ls : List Spec.Line) : Spec.Session.Context :=
  {env,state := .running (env.state w (.listing loc ls))}

def breaking (w : Spec.Workspace) (env : Runtime) (loc : Option Nat) :
    Spec.Session.Context := {env,state := .running (env.state w (.interrupted loc))}

inductive Suspended : Spec.Session.Context → MachineState → Prop where
  | next {w} {env : Runtime} {shadow loc s m pre r post last}
      (live : Live w env shadow textpc%L.writeLine s m)
      (p : Position w shadow pre (r::post)) (base : s.get .X10 = .ofNat 64 (address pre))
      (num : s.get .X5 = .ofNat 64 r.number) (location : LocationAt s loc)
      (column : s.get .X13 = .ofNat 64 env.column) (bound : last ≤ 65529) (hi : s.get .X8 = .ofNat 64 last) :
      Suspended (waiting w env loc (r.source::rows post last)) m
  | stop {w} {env : Runtime} {shadow loc s m} (live : Live w env shadow textpc%L.Linterrupt s m)
      (site : LocationAt s loc) (column : s.get .X13 = .ofNat 64 env.column) : Suspended (breaking w env loc) m

end Listing
end GWBasic.Proofs.Text.Control
