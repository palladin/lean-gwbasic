import GWBasic.Proofs.Text.Listing.Following
import GWBasic.Proofs.Text.Listing.Newline

/-! A successful poll writes exactly one line and then either asks
about another row or returns to the editor. -/

namespace GWBasic.Proofs.Text.Control.Listing

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended (start first before after records)
open Interactive.Entry (Frame located get_put compared splitGas)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc pc' : Int64}
  {s t : CPU.State} {m u : MachineState} {n gas : Nat} {pre post : List Row} {r : Row} {P : Invariant}

variable {loc : Option Nat} {last : Nat}

open Interactive.Entry (compared_ge get_compared map_output)

open Interactive.Entry (encoded encoded_append output_match)
open Interactive.Entry.Flow (output_append)

private theorem lift (env : Spec.Environment) (x : Spec.Response) :
    mapNext (fun state => ({env,state} : Spec.Session.Context)) (mapNext Spec.Session.resumeBasic x) =
      Spec.Session.lift env x := by
  induction x with
  | pure c => cases c <;> rfl
  | impure op k ih =>
    simp only [Spec.Session.lift,mapNext] at *
    congr 1
    exact funext ih

theorem equation (w : Spec.Workspace) (env : Runtime) (loc : Option Nat)
    (l : Spec.Line) (ls : List Spec.Line) :
    Spec.Session.transition .terminal (waiting w env loc (l::ls)) =
      output (encoded l.text) (output [13,10] (Spec.Session.lift env
        (Spec.listLines .terminal (env.reset.state {w with current := l.number} (.listing loc (l::ls))) loc ls))) := by
  let st : Spec.State := env.state w (.listing loc (l::ls))
  change mapNext (fun state => ({env,state} : Spec.Session.Context))
    (mapNext Spec.Session.resumeBasic (Spec.step .terminal st)) = _
  rw [lift,Spec.step]
  change Spec.Session.lift env (output (encoded (l.text ++ "\r\n")) _) = _
  rw [encoded_append,output_append,Spec.Session.lift,map_output,map_output]
  rfl

theorem resume (live : Live w env shadow textpc%L.writeLine s m)
    (p : Position w shadow pre (r::post)) (base : s.get .X10 = .ofNat 64 (address pre))
    (num : s.get .X5 = .ofNat 64 r.number) (site : LocationAt s loc) (_column : s.get .X13 = .ofNat 64 env.column)
    (bound : last ≤ 65529) (hi : s.get .X8 = .ofNat 64 last) :
    Matches (Related P) (Spec.Session.transition .terminal
      (waiting w env loc (r.source :: rows post last)))
      (Console.cycle .terminal Console.statementSlice (.running none m)) := by
  obtain ⟨g,t,u,left,printed,shown⟩ := write live p base num (reserve := 64) (gas := Console.statementSlice) (by decide)
  have whereAt := site.keep (printed.preserved.reg _ (by decide)) (printed.preserved.reg _ (by decide))
  obtain ⟨k,rfl⟩ := splitGas g 12
  obtain ⟨v,b,fr,ready,zero,eol⟩ := newline printed.live whereAt k
  have pos : v.get .X4 = .ofNat 64 (address (pre ++ [r])) := by
    rw [fr.reg _ (by decide),printed.next]
    simp [address,start,records,Nat.add_assoc]
  rw [equation,shown,eol]
  apply output_match
  apply output_match
  exact following (env:=env.reset) (gas := k) ready (p.shift.current r.number) pos
    (whereAt.keep (fr.reg _ (by decide)) (fr.reg _ (by decide))) zero bound
    ((fr.reg _ (by decide)).trans ((printed.preserved.reg _ (by decide)).trans hi)) _ (by omega)

theorem correct {x : Spec.Session.Context} (wait : Suspended x m) :
    Matches (Related P) (Spec.Session.transition .terminal x)
      (Console.cycle .terminal Console.statementSlice (.running none m)) := by
  cases wait with
  | next live p base num site col bound hi => exact resume live p base num site col bound hi
  | stop live site col => exact break_correct live site col

end GWBasic.Proofs.Text.Control.Listing
