import GWBasic.Proofs.Text.Control.Path
import GWBasic.Proofs.Text.Statement.Read

/-! The shared nextChar subroutine skips the current byte and all
immediately following spaces, then returns through X30. -/

namespace GWBasic.Proofs.Text.Control.Path

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas SpaceLoop leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}


open Interactive.Entry (afterSpaces compared read_put)
open Statement (fetchNext fetch_frame)

verify_text L.nextChar .. L.skipSpace_16

private theorem read : Statement.Reads region textpc%L.nextChar textpc%L.skipSpace_8 := by
  change ∀ g s, exec (g+3) textpc%L.nextChar s = exec g textpc%L.skipSpace_8 (fetchNext s)
  read_steps more (textstep%L.nextChar) (textstep%L.skipSpace) (textstep%L.skipSpace_4)

variable {bs : List UInt8} {b : UInt8}

private theorem inspect (cur : Cursor stop (b::bs) s) (gas : Nat) :
    ∃ t, Frame s t Changes ∧ Cursor stop bs t ∧
      exec (gas+5) textpc%L.nextChar s =
        exec gas (if bs.headD 0 = 32 then textpc%L.nextChar else textpc%L.skipSpace_16) t := by
  let a := fetchNext s
  let t := compared a .X1 32
  have cmp : t.equal = true ↔ bs.headD 0 = 32 := by
    change (a.get .X1 == 32) = true ↔ _
    rw [cur.next.head,beq_iff_eq]
    exact Interactive.Entry.Scan.byte_eq (v := 32)
  refine ⟨t,(fetch_frame s).cmp,cur.next.keep Frame.refl.cmp,?_⟩
  have step : exec (gas+5) textpc%L.nextChar s = exec (gas+2) textpc%L.skipSpace_8 a :=
    read (gas+2) s
  rw [step,more (textstep%L.skipSpace_8 a),more (textstep%L.skipSpace_12 _)]
  change exec gas (if t.equal then textpc%L.nextChar else textpc%L.skipSpace_16) t = _
  simp only [cmp]

theorem nextChar {bs : List UInt8} {b : UInt8} {s : CPU.State} (cur : Cursor stop (b::bs) s) (gas : Nat) :
    ∃ t, Frame s t Changes ∧ Cursor stop (afterSpaces bs) t ∧
      exec (gas+5+leading bs*5+1) textpc%L.nextChar s = exec gas (CPU.returnPC s .X30) t := by
  by_cases space : bs.headD 0 = 32
  · cases bs with
    | nil => contradiction
    | cons c bs =>
      change c = 32 at space
      subst c
      obtain ⟨a,fr,ptr,step⟩ := inspect cur (gas+5+leading bs*5+1)
      rw [ite_eq_left (by rfl)] at step
      obtain ⟨t,keep,last,run⟩ := nextChar ptr gas
      rw [fr.ret] at run
      have le : leading (32::bs) = leading bs + 1 := by simp [leading]
      refine ⟨t,fr.trans keep,last,?_⟩
      rw [le,show gas+5+(leading bs+1)*5+1 = gas+5+leading bs*5+1+5 by omega,step,run]
  · have same : afterSpaces bs = bs ∧ leading bs = 0 := by
      cases bs with
      | nil => exact ⟨rfl,rfl⟩
      | cons c bs => change c ≠ 32 at space; simp [afterSpaces,leading,space]
    obtain ⟨a,fr,ptr,step⟩ := inspect cur (gas+1)
    rw [ite_eq_right space] at step
    refine ⟨a,fr,by rw [same.1];exact ptr,?_⟩
    rw [same.2,show gas+5+0*5+1 = gas+1+5 from by omega,
      step,more (textstep%L.skipSpace_16 _),fr.ret]
termination_by bs.length

abbrev nextRegs : List XReg := .X30 :: Changes

theorem callNext (h : Active w env shadow loc lines pc s m)
    (cur : Cursor stop (b::bs) s)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar
      (s.put .X30 dst.toUInt64.toBitVec)))
    (budget : need+7+leading bs*5 ≤ gas) (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, need ≤ g ∧ Active w env shadow loc lines dst t u ∧
      Frame s t nextRegs ∧ Cursor stop (afterSpaces bs) t ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  have fr : Frame s a [.X30] := Frame.refl.put (by decide)
  have link : CPU.returnPC a .X30 = dst := by unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl]
  obtain ⟨t,keep,last,run⟩ := nextChar (Reference.keep cur fr) 0
  rw [link] at run
  have all : Frame s t nextRegs := (fr.weaken (by decide)).trans (keep.weaken (by decide))
  have path := (more (gas := 0+5+leading bs*5+1) bl (by simp [region,ordinary])).trans run
  obtain ⟨g,rfl⟩ := splitGas gas (0+5+leading bs*5+1+1)
  obtain ⟨u,active,eq⟩ := reach h all path g
  exact ⟨g,t,u,by omega,active,all,last,eq⟩

end GWBasic.Proofs.Text.Control.Path
