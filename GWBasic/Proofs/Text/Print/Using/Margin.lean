import GWBasic.Proofs.Text.Print.Using.Fetch

/-! The literal scan either reaches the first hash or signals Illegal function call without reading past the end. -/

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


abbrev scanRegs : List XReg := [.X0,.X5]

theorem margin (h : At n textpc%L.maskPrefix s m) (win : Window s m.data cs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t scanRegs ∧
      At n (if atField cs = [] then textpc%L.illegal else textpc%L.fieldStartMask) t u ∧
      Window t u.data (atField cs) ∧ t.get .X5 = s.get .X5 + .ofNat 64 (literal cs).length ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+(7*cs.length+2)) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction cs generalizing s m gas with
  | nil =>
    obtain ⟨t,u,fr,last,k,eq⟩ := check .margin h win gas
    rw [ite_eq_left rfl] at last
    exact ⟨gas,t,u,by omega,fr.weaken (by decide),last,win.keep h last fr k,
      by simp [literal,fr.reg .X5 (by decide)],k,eq⟩
  | cons c cs ih =>
    let j := gas+(7*cs.length+2)
    obtain ⟨a,b,fa,ha,wa,byte,kb,eb⟩ := fetch .margin h win (j+4)
    have test := steps% L.maskPrefix_12 .. L.maskPrefix_16 from a
    have hash : (compared a .X0 35).equal = true ↔ c = '#' := by
      rw [compared_eq,beq_iff_eq];exact byte 35
    rw [show gas+(7*(c::cs).length+2) = j+4+3 by simp [j];omega,eb]
    have ptr := fa.reg .X5 (by decide)
    by_cases yes : c = '#'
    · subst c
      rw [ite_eq_left (hash.mpr rfl)] at test
      obtain ⟨g,u,low,last,k,run⟩ := ha.walk test (j+2)
      have f : Frame a (compared a .X0 35) [] := Frame.refl.cmp
      exact ⟨g,_,u,by unfold j at low;omega,(fa.weaken (by decide)).trans (f.weaken (by decide)),
        last,wa.keep ha last f k,by simp [literal,ptr,get_compared],kb.trans k,run⟩
    rw [ite_eq_right (mt hash.mp yes)] at test
    let r := compared a .X0 35
    let t := r.put .X5 (r.get .X5+1)
    have path := test.add (steps% L.maskPrefix_20 .. L.maskPrefix_24 from r)
    have f : Frame a t scanRegs := Frame.refl.cmp.put (by decide)
    obtain ⟨g,d,low,hd,kd,ed⟩ := ha.walk path j
    have pos : t.get .X5 = a.get .X5+1 := by simp [t,r,get_put,get_compared]
    have next := wa.advance ha hd f kd pos
    obtain ⟨l,rfl⟩ := splitGas g (7*cs.length+2) (by unfold j at low;omega)
    obtain ⟨i,z,u,le,fz,last,result,endPtr,ku,eu⟩ := ih hd next l
    rw [show atField (c::cs) = atField cs by simp [atField,literalStep,yes]]
    refine ⟨i,z,u,by unfold j at low;omega,(fa.weaken (by decide)).trans (f.trans fz),last,result,?_,
      kb.trans (kd.trans ku),ed.trans eu⟩
    rw [endPtr,pos,ptr,literalStep,ite_eq_right yes,List.length_cons,BitVec.ofNat_add,
      BitVec.add_assoc,BitVec.add_comm (.ofNat 64 (literal cs).length)]
    rfl

end GWBasic.Proofs.Text.Print.Using
