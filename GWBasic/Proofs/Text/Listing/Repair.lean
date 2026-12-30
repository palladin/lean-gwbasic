import GWBasic.Proofs.Text.Control.Report

/-! A stored syntax diagnostic marks the pending correction with X24 =
2. The location printer must preserve this flag and the failing line. -/

namespace GWBasic.Proofs.Text.Control.Repair

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas transfer encoded map_output)
open Interactive.Entry.Extended.Diagnostic
open Interactive.Entry.Flow (output_append)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Spec.Environment} {n gas : Nat}
  {s t : CPU.State} {m u : MachineState} {P : Invariant}


verify_text L.syntax_112 .. L.syntax_116
verify_text L.ok_56 .. L.ok_64

abbrev regs : List XReg := .X24 :: Location.changes

def message (n : Nat) := encoded "Syntax error" ++ Location.suffix n

theorem announceError {col : Nat} (mode : s.get .X24 = 1) (value : s.get .X12 = .ofNat 64 n)
    (small : n ≤ 65529) (bound : col ≤ 80) (column : s.get .X13 = .ofNat 64 col) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t regs ∧ t.get .X13 = 0 ∧ t.get .X24 = 2 ∧
      exec (gas+156) textpc%L.syntax s = output (Entry.Display.margin col ++ message n) (exec g textpc%L.ok t) := by
  obtain ⟨k,a,lo,fr,begin⟩ := announce (pc := textpc%L.syntax) (next := textpc%L.syntax_4)
    (fun _ s => more (textstep%L.syntax s)) (fun _ s => more (textstep%L.syntax_4 s))
    syntax_message bound column (gas+106)
  obtain ⟨j,rfl⟩ := splitGas k 106
  let v := (compared a .X24 1).put .X24 2
  have keep : Frame s v regs := ((fr.weaken (by decide)).cmp).put (by decide)
  have mark : v.get .X24 = 2 := by simp [v,get_put]
  have pre : exec (j+106) textpc%L.syntax_104 a = exec (j+102) textpc%L.location v := by
    rw [more (textstep%L.syntax_104 _),more (textstep%L.syntax_108 _),compared_eq,fr.reg _ (by decide),mode,
      ite_eq_right (by decide),more (textstep%L.syntax_112 _),more (textstep%L.syntax_116 _)]
  obtain ⟨g,t,left,last,zero,ending⟩ := Location.stored (s := v) (by rw [mark];decide) small
    ((keep.reg _ (by decide)).trans value) j
  refine ⟨g,t,by omega,keep.trans (last.weaken (by decide)),zero,(last.reg _ (by decide)).trans mark,?_⟩
  rw [pre,ending,←output_append,←output_append,List.append_assoc] at begin
  exact begin

abbrev restoring : List XReg := .X7 :: .X24 :: promptRegs

theorem redirect (mode : s.get .X24 = 2) (column : s.get .X13 = 0)
    (value : s.get .X12 = .ofNat 64 n) :
    ∃ t, Frame s t restoring ∧ t.get .X13 = 0 ∧ t.get .X7 = .ofNat 64 n ∧
      exec 23 textpc%L.ok_8 s = output [79,107,13,10] (exec 0 textpc%L.editLine t) := by
  obtain ⟨a,fr,path⟩ := prompt_body column 5
  let v := (compared a .X24 2).put .X24 0
  let t := v.put .X7 (v.get .X12)
  have last : Frame s t restoring := (((fr.weaken (by decide)).cmp).put (by decide)).put (by decide)
  have zero : t.get .X13 = 0 := by
    simp [t,v,get_put,get_compared,fr.reg _ (by decide : XReg.X13 ∉ promptRegs),column]
  refine ⟨t,last,zero,?_,path.trans ?_⟩
  · simp [t,v,get_put,get_compared,fr.reg _ (by decide : XReg.X12 ∉ promptRegs),value]
  · rw [more (textstep%L.ok_48 _),more (textstep%L.ok_52 _),compared_eq,fr.reg _ (by decide),mode,
      ite_eq_right (by decide),more (textstep%L.ok_56 _),more (textstep%L.ok_60 _),more (textstep%L.ok_64 _)]


end GWBasic.Proofs.Text.Control.Repair
