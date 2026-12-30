import GWBasic.Proofs.Text.Print.Using.Run

/-! The period consumes one column even if no fractional digit follows it. A mask without a period goes straight to the end of the field. -/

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


theorem fraction (h : At n (Part.integral.exit cs) s m) (win : Window s m.data cs)
    (zero : s.get .X7 = 0) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t countRegs ∧ At n textpc%L.maskEnd t u ∧
      Window t u.data (cs.drop (decimals cs)) ∧ t.get .X5 = s.get .X5+.ofNat 64 (decimals cs) ∧
      t.get .X7 = .ofNat 64 (decimals cs - 1) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2043) (.running none m) = Console.cycle .terminal g (.running none u) := by
  by_cases dot : cs.head? == some '.'
  · rw [Part.exit,ite_eq_left dot] at h
    obtain ⟨ds,rfl⟩ : ∃ ds, cs = '.'::ds := by
      cases cs with
      | nil => contradiction
      | cons c cs => simp at dot;exact ⟨_,by rw [dot]⟩
    obtain ⟨b,hb,kb,eb⟩ := h.step (textstep%L.fractionalHashes _) (gas+2042)
    let a := s.put .X5 (s.get .X5+1)
    have fa : Frame s a countRegs := Frame.refl.put (by decide)
    have pos : a.get .X5 = s.get .X5 + 1 := by simp [a,get_put]
    have wa := win.advance h hb fa kb pos
    have := wa.short
    obtain ⟨j,eq⟩ := splitGas (gas+2042) (8*ds.length+2)
    obtain ⟨g,t,u,low,ft,last,buf,ptr,cnt,k,run⟩ := countHashes .fractional hb wa j
    rw [show decimals ('.'::ds) = 1+hashes ds from rfl,Nat.add_comm 1,List.drop_succ_cons]
    refine ⟨g,t,u,by omega,fa.trans ft,last,buf,?_,?_,kb.trans k,by rw [eb,eq,run]⟩
    · rw [ptr,pos,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm (.ofNat 64 (hashes ds))];rfl
    simp [cnt,Part.count,get_put,zero]
  rw [Part.exit,ite_eq_right dot] at h
  rw [decimals,ite_eq_right dot]
  exact ⟨gas+2043,s,m,by omega,.refl,h,win,by simp,zero,.refl _,rfl⟩

theorem digitsRun (h : At n textpc%L.fieldHashes s m) (win : Window s m.data ('#'::cs))
    (zero : s.get .X7 = 0) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t countRegs ∧ At n textpc%L.maskEnd t u ∧
      Window t u.data (afterField ('#'::cs)) ∧
      t.get .X5 = s.get .X5+.ofNat 64 (fieldWidth ('#'::cs)) ∧
      t.get .X7 = .ofNat 64 (decimals (afterWhole ('#'::cs)) - 1) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4086) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := h.step (textstep%L.fieldHashes _) (gas+4085)
  let a := s.put .X5 (s.get .X5+1)
  have fa : Frame s a countRegs := Frame.refl.put (by decide)
  have pos : a.get .X5 = s.get .X5 + 1 := by simp [a,get_put]
  have wa := win.advance h hb fa kb pos
  have := wa.short
  obtain ⟨j,eq⟩ := splitGas (gas+4085) (8*cs.length+2)
  obtain ⟨l,c,d,lo,fc,hc,buf,ptr,cnt,kd,ed⟩ := countHashes .integral hb wa j
  obtain ⟨i,rfl⟩ := splitGas l 2043
  obtain ⟨g,t,u,low,ft,last,result,endPtr,val,k,run⟩ := fraction hc buf
    (by simp [cnt,Part.count,get_put,zero]) i
  rw [afterField,fieldWidth,nextHash,hashCount,ite_eq_left rfl]
  refine ⟨g,t,u,by omega,fa.trans (fc.trans ft),last,result,?_,val,kb.trans (kd.trans k),by rw [eb,eq,ed,run]⟩
  rw [endPtr,ptr,pos,BitVec.ofNat_add,BitVec.ofNat_add,←BitVec.add_assoc,
    BitVec.add_assoc (s.get .X5) 1,BitVec.add_comm (.ofNat 64 (hashes cs))]
  rfl

end GWBasic.Proofs.Text.Print.Using
