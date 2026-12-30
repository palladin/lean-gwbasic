import GWBasic.Proofs.Text.Control.Live
import GWBasic.Proofs.Text.Statement.Tick

/-! Enter a selected record, updating the execution line and loading
the first non-space token. Self jumps can re-enter at restartLine. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended
open Interactive.Entry (Frame located get_put splitGas afterSpaces leading leading_le SpaceLoop)
open Kraken.AArch64 (MachineState XReg)

def stop (pre : List Row) (r : Row) := address pre + 2 + (body r.encoded).length

structure AtLine (w : Spec.Workspace) (env : Spec.Environment) (packed : Spec.Workspace)
    (pre : List Row) (r : Row) (post : List Row) (pc : Int64)
    (s : CPU.State) (m : MachineState) : Prop where
  live : Live w env packed pc s m
  position : Position w packed pre (r::post)
  base : s.get .X10 = .ofNat 64 (address pre)
  number : s.get .X12 = .ofNat 64 r.number
  mode : s.get .X24 = 1
  cursor : Statement.Cursor (stop pre r) (afterSpaces (body r.encoded)) s

namespace Enter

verify_text L.enterRecord .. L.storedSpace_20

def region : Block.Region where
  cut pc := pc == textpc%L.nextStatement

noncomputable def exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

theorem spaces : SpaceLoop exec textpc%L.storedSpace textpc%L.nextStatement := by
  space_steps more (textstep%L.storedSpace) (textstep%L.storedSpace_4)
    (textstep%L.storedSpace_8) (textstep%L.storedSpace_12)
    (textstep%L.storedSpace_16) (textstep%L.storedSpace_20)

variable {w packed : Spec.Workspace} {env : Spec.Environment} {pre post : List Row} {r : Row}
  {s t : CPU.State} {m u : MachineState} {gas need : Nat}

theorem restart (live : Live w env packed textpc%L.restartLine s m)
    (p : Position w packed pre (r::post)) (base : s.get .X10 = .ofNat 64 (address pre))
    (num : s.get .X12 = .ofNat 64 r.number) (mode : s.get .X24 = 1)
    (budget : need+13775 ≤ gas) :
    ∃ g t u, need ≤ g ∧ Frame s t Statement.Changes ∧
      AtLine w env packed pre r post textpc%L.nextStatement t u ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  have line := live.recordAt p
  have buf := line.bytes
  rw [record,List.append_assoc,bytesAt.append] at buf
  have fits := line.fits
  rw [record_length] at fits
  have bound : (body r.encoded).length ≤ 2295 := line.short
  have lead := leading_le (body r.encoded)
  obtain ⟨k,rfl⟩ : ∃ k, gas = k+4+leading (body r.encoded)*6+1 :=
    ⟨gas-(5+leading (body r.encoded)*6),by omega⟩
  let a := s.put .X4 (s.get .X10+2)
  have fr : Frame s a Statement.Changes := Frame.refl.put (by decide)
  have index : a.get .X4 = .ofNat 64 (address pre+2) := by
    simp [a,get_put,base,BitVec.ofNat_add]
  have mem : bytesAt a (address pre+2) (body r.encoded ++ [0]) := buf.2.same rfl
  obtain ⟨t,mt,rt,idx,first,path⟩ := spaces.run k (by omega) mem index
  have kept : Frame s t Statement.Changes := fr.trans ⟨mt,rt⟩
  have endPtr : stop pre r - (body r.encoded).length = address pre+2 := Nat.add_sub_cancel _ _
  have cursor : Statement.Cursor (stop pre r) (afterSpaces (body r.encoded)) t := by
    apply Statement.Cursor.skip
    · unfold stop; omega
    · unfold stop; omega
    · rw [endPtr];exact mem.same mt
    · rw [endPtr];exact idx
    · exact first
  have run := (more (textstep%L.restartLine s) (gas := k+4+leading (body r.encoded)*6)).trans path
  obtain ⟨u,actual,upper,_,same⟩ := Block.reaches live.here.rep
    (run.trans (Block.exit (region := region) (pc := textpc%L.nextStatement) (by decide +kernel) k t))
  exact ⟨k,t,u,by omega,kept,⟨live.move kept actual upper,p,(kept.reg _ (by decide)).trans base,
    (kept.reg _ (by decide)).trans num,(kept.reg _ (by decide)).trans mode,cursor⟩,same⟩

abbrev changes : List XReg := [.X12,.X24,.X27,.X1,.X4]

theorem record (live : Live w env packed textpc%L.enterRecord s m)
    (p : Position w packed pre (r::post)) (base : s.get .X10 = .ofNat 64 (address pre))
    (num : s.get .X5 = .ofNat 64 r.number) (budget : need+13777 ≤ gas) :
    ∃ g t u, need ≤ g ∧ Frame s t changes ∧
      AtLine w env packed pre r post textpc%L.nextStatement t u ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,set,first,k1⟩ := Block.single live.here.rep
    (by change (textpc%L.enterRecord : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.enterRecord s)
  obtain ⟨b,mode,second,k2⟩ := Block.single first
    (by change (textpc%L.enterRecord_4 : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.enterRecord_4 _)
  let v := (s.put .X12 (s.get .X5)).put .X24 1
  have fr : Frame s v changes := (Frame.refl.put (by decide)).put (by decide)
  have next := live.move fr second (k1.trans k2)
  obtain ⟨g,t,u,ge,last,atLine,run⟩ := restart next p (by simp [v,get_put,base])
    (by simp [v,get_put,num]) (by simp [v,get_put])
    (gas := k) (need := need) (by omega)
  exact ⟨g,t,u,ge,fr.trans (last.weaken (by decide)),atLine,
    (Statement.internal_cycle set (k+1)).trans ((Statement.internal_cycle mode k).trans run)⟩

end Enter
end GWBasic.Proofs.Text.Control
