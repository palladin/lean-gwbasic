import GWBasic.Proofs.Text.Print.Using.Hashes

/-! The counters and pointer displacement after each run agree with takeWhile and drop, including empty runs. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}
open Expression.Calls (Space Slot)
open Spec.Text (Field)
variable {fmt : Field}

open ImageIndex (opcode codeSize)
variable {pat : Pattern} {off cols col : Nat} {str : String}

open Entry.Flow (head packed size)
open Entry.Store.Extended (CodeOK)
open Entry.Packed (Holds)
open Statement (Fragment Cursor)
open Expression (Stack args rest budget Input Success Top Consumed)
open Expression.Temps (Kept Count skipCost)
open Spec (Code Datum)
open Spec.Session (perform lift)
open Evaluation (Focus)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {stop : Nat} {xs ys raw tail : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}

variable {mask : String} {ls : List Char}

open High (HasByte)


theorem countHashes (part : Part) (h : At n part.mode.startPC s m) (win : Window s m.data cs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t countRegs ∧ At n (part.exit (afterWhole cs)) t u ∧
      Window t u.data (afterWhole cs) ∧ t.get .X5 = s.get .X5+.ofNat 64 (hashes cs) ∧
      t.get .X7 = s.get .X7+.ofNat 64 (part.count (hashes cs)) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+(8*cs.length+2)) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction cs generalizing s m gas with
  | nil =>
    obtain ⟨t,u,fr,last,k,eq⟩ := check part.mode h win gas
    rw [ite_eq_left rfl,show part.mode.endPC = part.exit (afterWhole []) by cases part <;> rfl] at last
    refine ⟨gas,t,u,by omega,fr.weaken (by decide),last,win.keep h last fr k,?_,?_,k,eq⟩
    · simp [hashes,fr.reg .X5 (by decide)]
    · cases part <;> simp [Part.count,hashes,fr.reg .X7 (by decide)]
  | cons c cs ih =>
    let j := gas+(8*cs.length+2)
    obtain ⟨a,b,fa,ha,wa,byte,kb,eb⟩ := fetch part.mode h win (j+5)
    rw [show gas+(8*(c::cs).length+2) = j+5+3 by simp [j];omega,eb]
    have ptr := fa.reg .X5 (by decide)
    have cnt := fa.reg .X7 (by decide)
    by_cases eq : c = '#'
    · subst c
      obtain ⟨t,ft,path,pos,val⟩ := hashPath part byte
      obtain ⟨g,d,low,hd,kd,ed⟩ := ha.walk path j
      have next := wa.advance ha hd ft kd pos
      obtain ⟨l,rfl⟩ := splitGas g (8*cs.length+2) (by unfold j at low;omega)
      obtain ⟨i,z,u,le,fz,last,result,endPtr,endCnt,ku,eu⟩ := ih hd next l
      rw [nextHash,hashCount,ite_eq_left rfl]
      refine ⟨i,z,u,by unfold j at low;omega,(fa.weaken (by decide)).trans (ft.trans fz),last,result,?_,?_,
        kb.trans (kd.trans ku),ed.trans eu⟩
      · rw [endPtr,pos,ptr,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm (.ofNat 64 (hashes cs))];rfl
      rw [endCnt,val,cnt]
      cases part with
      | integral => simp [Part.count]
      | fractional =>
        simp only [Part.count,BitVec.ofNat_add,BitVec.add_assoc]
        rw [BitVec.add_comm (.ofNat 64 1)]
    obtain ⟨t,ft,path⟩ := endPath part byte eq cs
    obtain ⟨g,u,low,last,k,run⟩ := ha.walk path (j+1)
    rw [show afterWhole (c::cs) = c::cs by simp [afterWhole,hashCount,eq],hashCount,ite_eq_right eq]
    refine ⟨g,t,u,by unfold j at low;omega,(fa.weaken (by decide)).trans (ft.weaken (by decide)),
      last,wa.keep ha last ft k,?_,?_,kb.trans k,run⟩
    · simp [ft.reg .X5 (by decide),ptr]
    cases part <;> simp [Part.count,ft.reg .X7 (by decide),cnt]

end GWBasic.Proofs.Text.Print.Using
