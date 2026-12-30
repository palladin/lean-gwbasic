import GWBasic.Proofs.Text.Control.Arguments

/-! Enter the program after RUN or RUN n. The destination is chosen
after the reset, including the case of an undefined starting line. -/

namespace GWBasic.Proofs.Text.Control.Run

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineState XReg)

verify_text L.run .. L.runType
verify_text L.runFrom .. L.runAll_8

variable {w shadow : Spec.Workspace} {env : Runtime} {s : CPU.State}
  {m : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas n : Nat} {P : Invariant}

theorem all (h : Active w env shadow loc lines textpc%L.runAll s m) (pending : Spec.Pending)
    (budget : 15622 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env.clear
      (Spec.beginLine .terminal (env.clear.state (fresh w) pending) w.lines))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 1835
  obtain ⟨a,b,ready,_,clear⟩ := h.clear (dst := textpc%L.runAll_4) (textstep%L.runAll s) (k+2)
  obtain ⟨v,set,first,upper⟩ := Block.single ready.here.rep
    (by change (textpc%L.runAll_4 : Int64) ≠ ImageIndex.pollPC;decide +kernel)
    (textstep%L.runAll_4 a)
  obtain ⟨u,jump,here,kept⟩ := Block.single first
    (by change (textpc%L.runAll_8 : Int64) ≠ ImageIndex.pollPC;decide +kernel)
    (textstep%L.runAll_8 _)
  let t := a.put .X10 1024
  have fr : Frame a t [.X10] := Frame.refl.put (by decide)
  have live := ready.toLive.move fr here (upper.trans kept)
  obtain ⟨rows,pos,eq⟩ := first_row live.saved.table
  change w.lines = _ at eq
  have path := clear.trans ((Statement.internal_cycle set (k+1)).trans (Statement.internal_cycle jump k))
  rw [path,eq]
  exact beginLine live pos (by simp [t,get_put];rfl) ((fr.reg _ (by decide)).trans ready.column)
    (ready.frames.same fr.mem) (by rw [fr.reg _ (by decide)];exact ready.origin.normal) pending (by omega)

theorem fromLine (h : Active w env shadow loc lines textpc%L.runFrom_4 s m)
    (value : s.get .X17 = .ofNat 64 n) (small : n ≤ 65529)
    (pending : Spec.Pending) (body : Spec.Code) (budget : 678934 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env.clear (Spec.jump .terminal (env.clear.state (fresh w) pending)
      ⟨loc,body,lines⟩ n)) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 1834
  obtain ⟨a,b,ready,number,clear⟩ := h.clear (dst := textpc%L.runFrom_8) (textstep%L.runFrom_4 s) (k+1)
  obtain ⟨u,jump,here,kept⟩ := Block.single ready.here.rep
    (by change (textpc%L.runFrom_8 : Int64) ≠ ImageIndex.pollPC;decide +kernel)
    (textstep%L.runFrom_8 a)
  have fr : Frame a a [] := .refl
  have active := ready.keep fr (ready.toLive.move fr here kept)
  have path := clear.trans (Statement.internal_cycle jump k)
  rw [path]
  exact active.jump (number.trans value) small pending body (by omega)

end GWBasic.Proofs.Text.Control.Run
