import GWBasic.Proofs.Text.Listing.Poll
import GWBasic.Proofs.Text.Prefix

/-! LIST writes a real CR and LF after the last byte of each row. -/

namespace GWBasic.Proofs.Text.Control.Listing

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended (start first before after records)
open Interactive.Entry (Frame located get_put compared splitGas)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Spec.Environment} {pc pc' : Int64}
  {s t : CPU.State} {m u : MachineState} {n gas : Nat} {pre post : List Row} {r : Row} {P : Invariant}

variable {loc : Option Nat} {last : Nat}

open Interactive.Entry (compared_ge get_compared map_output)

open Interactive.Entry.Display (newlineRegs)

verify_text L.listEol_8 .. L.listEol_8

private theorem crlf (site : LocationAt s loc) (gas : Nat) :
    ∃ t, Frame s t newlineRegs ∧ t.get .X13 = 0 ∧
      Interactive.Entry.Extended.Diagnostic.exec (gas+12) textpc%L.listEol s =
        output [13,10] (Interactive.Entry.Extended.Diagnostic.exec gas textpc%L.listEol_12 t) := by
  let a := (compared s .X24 3).put .X30 textpc%L.listEol_12
  obtain ⟨t,path,fr,zero⟩ := Interactive.Entry.Display.Extended.newline a gas
  have link : CPU.returnPC a .X30 = textpc%L.listEol_12 := by
    rw [CPU.returnPC]; unfold a; rw [get_put,ite_eq_left rfl];rfl
  rw [link] at path
  have start : Frame s a newlineRegs := Frame.refl.cmp.put (by decide)
  refine ⟨t,start.trans fr,zero,?_⟩
  have ne : ¬(s.get .X24 == 3) = true := by simpa using (normal site).2
  rw [Interactive.Entry.Extended.Diagnostic.more (textstep%L.listEol _),
    Interactive.Entry.Extended.Diagnostic.more (textstep%L.listEol_4 _),Interactive.Entry.compared_eq,
    ite_eq_right ne,Interactive.Entry.Extended.Diagnostic.more (textstep%L.listEol_8 _)]
  exact path

theorem newline (live : Live w env shadow textpc%L.listEol s m) (site : LocationAt s loc) (gas : Nat) :
    ∃ t u, Frame s t newlineRegs ∧ Live w env shadow textpc%L.listEol_12 t u ∧ t.get .X13 = 0 ∧
      Console.cycle .terminal (gas+12) (.running none m) =
        output [13,10] (Console.cycle .terminal gas (.running none u)) := by
  obtain ⟨t,fr,zero,path⟩ := crlf site 0
  obtain ⟨u,rep,kept,_,same⟩ := Block.append (region := Interactive.Entry.Extended.Diagnostic.region)
    (g := 12) (dst := located textpc%L.listEol_12 t) (bs := [13,10]) live.here.rep path gas
  exact ⟨t,u,fr,live.move fr rep kept,zero,same⟩

end GWBasic.Proofs.Text.Control.Listing
