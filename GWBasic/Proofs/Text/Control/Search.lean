import GWBasic.Proofs.Text.Control.Live
import GWBasic.Proofs.Text.Statement.New

/-! findLine is shared by program transfers, LIST and EDIT. Its
search stops at the first number at least as large as X7. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended
open Interactive.Entry (Frame located get_put compared splitGas)
open Kraken.AArch64 (MachineState XReg)

variable {w packed : Spec.Workspace} {env : Spec.Environment} {pc pc' : Int64}
  {s t : CPU.State} {m u : MachineState} {n gas need : Nat}

theorem search (live : Live w env packed textpc%L.findLine s m)
    (link : CPU.returnPC s .X30 = pc) (cut : region.cut pc = true)
    (number : s.get .X7 = .ofNat 64 n) (small : n ≤ 65535) (budget : need+663312 ≤ gas) :
    ∃ g t u, need ≤ g ∧ Frame s t findRegs ∧ Live w env packed pc t u ∧
      t.get .X10 = .ofNat 64 (start (before packed.lines n)) ∧
      t.get .X5 = .ofNat 64 (first (after packed.lines n)) ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  have fits := live.stored.capacity
  rw [←program_size] at fits
  have bound : (records (before packed.lines n)).length ≤ 60300 := by
    rw [← split_lines packed.lines n,List.flatMap_append,List.length_append] at fits
    unfold records
    omega
  obtain ⟨g,t,ge,path,fr,pos,val⟩ := findLine gas need live.saved.table.valid.toListing small
    (by omega) fits live.limit number live.stored.listing
  rw [link] at path
  obtain ⟨u,actual,upper,_,run⟩ := Block.reaches live.here.rep (path.trans (Block.exit cut g t))
  exact ⟨g,t,u,ge,fr,live.move fr actual upper,pos,val,run⟩

verify_text L.seekLine .. L.seekTarget_16

abbrev seekRegs : List XReg := [.X7,.X10,.X5,.X20,.X27,.X30]

theorem seek (live : Live w env packed textpc%L.seekTarget s m)
    (number : s.get .X17 = .ofNat 64 n) (small : n ≤ 65529) (budget : need+663314 ≤ gas) :
    ∃ g t u, need ≤ g ∧ Frame s t seekRegs ∧ Live w env packed textpc%L.seekTarget_8 t u ∧
      t.get .X7 = .ofNat 64 n ∧
      t.get .X10 = .ofNat 64 (start (before packed.lines n)) ∧
      t.get .X5 = .ofNat 64 (first (after packed.lines n)) ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,step,toCall,first⟩ := Block.single live.here.rep
    (by change (textpc%L.seekTarget : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.seekTarget s)
  let v := s.put .X7 (s.get .X17)
  obtain ⟨b,call,called,second⟩ := Block.single toCall
    (by change (textpc%L.seekTarget_4 : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.seekTarget_4 v)
  let x := v.put .X30 textpc%L.seekTarget_8
  have fr : Frame s x seekRegs := (Frame.refl.put (by decide)).put (by decide)
  have link : CPU.returnPC x .X30 = textpc%L.seekTarget_8 := by
    rw [CPU.returnPC]; unfold x; rw [get_put,ite_eq_left rfl]; rfl
  have num : x.get .X7 = .ofNat 64 n := by simp [x,v,get_put,number]
  have entry := live.move fr called (first.trans second)
  obtain ⟨g,t,u,ge,last,ret,pos,val,run⟩ := search entry link (by decide +kernel)
    num (by omega) (gas := k) (need := need) (by omega)
  exact ⟨g,t,u,ge,fr.trans (last.weaken (by decide)),ret,(last.reg _ (by decide)).trans num,pos,val,
    (Statement.internal_cycle step (k+1)).trans ((Statement.internal_cycle call k).trans run)⟩

end GWBasic.Proofs.Text.Control
