import GWBasic.Proofs.AArch64.Instructions

namespace GWBasic.AArch64.CPU

open GWBasic.AArch64.Machine

open Kraken.AArch64 (MachineData MachineState XReg CondCode)

set_option maxRecDepth 4096
variable {L : Kraken.Labels} {n i : Nat}

def jump (name : String) : Option (Rule L n i ⟨.W64, .B (.label name)⟩) :=
  match found : L.label? name with
  | none => none
  | some dst =>
    if ok : addressOK n dst then
      some ⟨fun s => {s with pc := dst}, by
        intro s d hd hs _ _
        exact ⟨⟨d, dst⟩, by rw [← Kraken.Labels.label!_of_label? found]; rfl,
          ⟨rfl, hd.pc _⟩, .refl d, hs.atPC ok⟩⟩
    else none

def call (name : String) : Option (Rule L n i ⟨.W64, .BL (.label name)⟩) :=
  match found : L.label? name with
  | none => none
  | some dst =>
    if ok : i + 1 < n ∧ addressOK n dst then
      some ⟨fun s => ({s with pc := dst} : State).put .X30 (s.pc + 4).toUInt64.toBitVec, by
        intro s d hd hs bound hi
        subst i
        refine ⟨⟨assign d .X30 (s.pc + 4).toUInt64.toBitVec, dst⟩, ?_,
          ⟨rfl, (hd.pc _).put _ _⟩, .assign d .X30 _ (by decide), (hs.atPC ok.2).call (addressOK.next hs.pc bound ok.1)⟩
        rw [← Kraken.Labels.label!_of_label? found]
        change @Except.ok String MachineState ⟨assign d .X30
          (BitVec.ofInt 64 (s.pc + 4).toBitVec.toInt), @Kraken.Labels.label! L name⟩ = _
        rw [BitVec.ofInt_toInt]
        rfl⟩
    else none

def ret (r : XReg) : Option (Rule L n i ⟨.W64, .RET r⟩) :=
  if ok : r = .X30 ∨ r = .X28 then
    some ⟨fun s => {s with pc := returnPC s r}, by
      intro s d hd hs _ _
      refine ⟨⟨d, returnPC s r⟩, ?_, ⟨rfl, hd.pc _⟩, .refl d, hs.atPC ?_⟩
      · change @Except.ok String MachineState ⟨d, Int64.ofInt ((val d r).take 64).signed⟩ = _
        rw [hd.values]
        simp [BitVec.take, BitVec.signed, returnPC]
        rfl
      · rcases ok with rfl | rfl
        · exact hs.lr
        · exact hs.link⟩
  else none

def branch (name : String) (cc : CondCode) (test : State → Bool)
    (agrees : ∀ {s d}, DataRep s d → cc.interp d.status = test s) :
    Option (Rule L n i ⟨.W64, .B_cond cc (.label name)⟩) :=
  match found : L.label? name with
  | none => none
  | some dst =>
    if ok : i + 1 < n ∧ addressOK n dst then
      some ⟨fun s => {s with pc := if test s then dst else s.pc + 4}, by
        intro s d hd hs bound hi
        subst i
        refine ⟨⟨d, if test s then dst else s.pc + 4⟩, ?_, ⟨rfl, hd.pc _⟩, .refl d, hs.atPC ?_⟩
        · change Kraken.Effects.run 0 (.require_exec_access ⟨s.pc, s.pc + 4⟩ (fun _ =>
            if cc.interp d.status then .done ⟨d, @Kraken.Labels.label! L name⟩
            else .done ⟨d, s.pc + 4⟩)) = _
          rw [agrees hd, Kraken.Labels.label!_of_label? found]
          split <;> rfl
        · split
          · exact ok.2
          · exact addressOK.next hs.pc bound ok.1⟩
    else none

def zeroBranch (r : XReg) (name : String) (nonzero : Bool) :
    Option (Rule L n i (if nonzero then ⟨.W64, .CBNZ (reg r) (.label name)⟩
      else ⟨.W64, .CBZ (reg r) (.label name)⟩)) :=
  match found : L.label? name with
  | none => none
  | some dst =>
    if ok : i + 1 < n ∧ addressOK n dst then
      some ⟨fun s => {s with pc :=
        if (if nonzero then s.get r != 0 else s.get r == 0) then dst else s.pc+4}, by
        intro s d hd hs bound hi
        subst i
        refine ⟨⟨d, if (if nonzero then s.get r != 0 else s.get r == 0) then dst else s.pc+4⟩,
          ?_,⟨rfl, hd.pc _⟩,.refl d,hs.atPC ?_⟩
        · rw [← Kraken.Labels.label!_of_label? found,←hd.vars]
          cases nonzero with
          | false =>
            change Kraken.Effects.run 0 (.require_exec_access ⟨s.pc,s.pc+4⟩ (fun _ =>
              if (val d r).take 64 == 0 then .done ⟨d,@Kraken.Labels.label! L name⟩
              else .done ⟨d,s.pc+4⟩)) = _
            by_cases z : (d.regs.getXReg r).toBitVec = 0#64 <;> simp [BitVec.take,val,z] <;> rfl
          | true =>
            change Kraken.Effects.run 0 (.require_exec_access ⟨s.pc,s.pc+4⟩ (fun _ =>
              if (val d r).take 64 != 0 then .done ⟨d,@Kraken.Labels.label! L name⟩
              else .done ⟨d,s.pc+4⟩)) = _
            by_cases z : (d.regs.getXReg r).toBitVec = 0#64 <;> simp [BitVec.take,val,z] <;> rfl
        · generalize (if nonzero then s.get r != 0 else s.get r == 0) = test
          split
          · exact ok.2
          · exact addressOK.next hs.pc bound ok.1⟩
    else none

end GWBasic.AArch64.CPU
