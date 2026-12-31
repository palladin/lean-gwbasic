import GWBasic.Proofs.Text.Expression.Coercion.Call
import GWBasic.Proofs.Text.Expression.Steps

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState)
open Statement (Fragment)
open Control (Correction)
open Spec (Code Datum)
open Interactive.Entry.Packed (Holds)
open Interactive.Entry.Flow (size)
open Temps (At)
open Spec.Session (perform)
open Control.Reference (keep)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs : Code} {P : Invariant} {last : Nat} {a n need : Nat} {v : Datum}
  {pending : Spec.Pending} {st : Stack} {b : UInt8}

namespace Coercion

open Calls (Space)
open Spec (Diagnostic Value)

variable {p q j : Nat} {next : Int64} {x : Value} {z : Int16}

/-! Form the unsigned sixteen-bit offset from magnitude and sign, including -32768. -/

verify_text L.signedWord_8 .. L.signedWord_8
verify_text L.signedWord_20 .. L.positiveWord_4

theorem mask (y : Word) : (y &&& 65535).toNat = y.toNat % 65536 := by
  rw [BitVec.toNat_and]
  change y.toNat &&& (2^16-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem encoded (val : Holds s (.integer z)) :
    ∃ t, Frame s t regs ∧ t.get .X17 = BitVec.ofNat 64 z.toUInt16.toNat ∧
      Path 4 textpc%L.signedWord_20 s (CPU.returnPC s .X30) t := by
  have br := Path.step (textstep%L.signedWord_20 s)
  have size := Entry.Packed.int16 z
  have lt := z.toUInt16.toNat_lt
  have bound : z.toUInt16.toNat < 65536 := lt
  have test : (s.get .X23 == 0) = true ↔ 0 ≤ z.toInt := by
    simpa [beq_iff_eq,bne_iff_ne] using not_congr (sign val)
  by_cases pos : 0 ≤ z.toInt
  · rw [ite_eq_left (test.mpr pos)] at br
    have run := br.add (steps% L.positiveWord .. L.positiveWord_4 from s)
    simp only [CPU.returnPC,get_put,reduceCtorEq,ite_false] at run
    refine ⟨_,Frame.refl.put (by decide),?_,run.extend (by decide)⟩
    rw [get_put,ite_eq_left rfl,←BitVec.toNat_inj,mask,val.2.2,BitVec.toNat_ofNat]
    omega
  rw [ite_eq_right (mt test.mp pos)] at br
  have run := br.add (steps% L.signedWord_24 .. L.positiveWord_4 from s)
  simp only [CPU.returnPC,get_put,reduceCtorEq,ite_false] at run
  refine ⟨_,(Frame.refl.put (by decide)).put (by decide),?_,run⟩
  rw [get_put,ite_eq_left rfl,ite_true,←BitVec.toNat_inj,mask,BitVec.toNat_ofNat]
  simp only [BitVec.shiftLeft_zero,BitVec.toNat_sub,show (0 : Word).toNat = 0 from rfl,val.2.2]
  omega

/-! The signedWord subroutine saves its caller's link, checks integer conversion and then applies the 16-bit mask. -/

inductive Offset (p : Nat) (dst : Int64) : Answer → Nat → Int64 → CPU.State → Prop
  | ok {x : Int16} {s : CPU.State} (val : s.get .X17 = BitVec.ofNat 64 x.toUInt16.toNat) :
      Offset p dst (.ok x) p dst s
  | error {d : Diagnostic} {q : Nat} {s : CPU.State} : Offset p dst (.error d) q (Control.failure d) s

theorem callWord (h : At n pc s m) (sp : Space m.data p)
    (lo : 196608 + 32 ≤ p) (val : Returned s m.data v)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.signedWord (s.put .X30 dst.toUInt64.toBitVec)))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g q final t u, gas ≤ g ∧ Frame s t regs ∧ At n final t u ∧ Space u.data q ∧
      Calls.Preserved p m.data u.data ∧ Offset p dst (integer v) q final t ∧
      Console.cycle .terminal (gas+381) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  have fa : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨b,hb,kb,xb⟩ := h.step bl (gas+380) plain
  obtain ⟨d,hd,sd,kd,slot,xd⟩ := Calls.saveLink hb (sp.keep kb) (by omega) (gas+378)
  have arg : Returned a d.data v := by
    cases val.keep fa kb with
    | num held => exact .num held
    | str tag str => exact .str tag (kd.string str)
  obtain ⟨_,i,q,pc,t,e,le,ft,he,se,ke,out,xe⟩ := callInteger hd sd (by omega) arg
    (dst := textpc%L.signedWord_12) (textstep%L.signedWord_8 _) (gas+6)
  have kept := ((Calls.Preserved.upper kb).trans kd).trans (ke.extend (by omega))
  have fr := (fa.weaken (by decide)).trans ft
  cases eq : integer v with
  | error err =>
    rw [eq] at out
    cases out
    exact ⟨i,_,_,_,_,by omega,fr,he,se,kept,.error,xb.trans (xd.trans xe)⟩
  | ok z =>
    rw [eq] at out
    cases out with
    | ok held =>
      have hi := sp.upper
      have off : p-16+16 = p := by omega
      obtain ⟨j,rfl⟩ := splitGas i 6
      obtain ⟨y,hy,sy,ky,xy⟩ := Calls.restoreLink he se (by omega) (slot.through (by omega) ke)
        hb.rep.safe.lr (j+4)
      rw [off] at sy ky
      let r := t.put .X30 (a.get .X30)
      have f : Frame t r [.X30] := Frame.refl.put (by decide)
      have lr : CPU.returnPC r .X30 = dst := by unfold CPU.returnPC r a;simp [get_put]
      obtain ⟨u,fu,value,path⟩ := encoded (held.frame f)
      rw [lr] at path
      obtain ⟨g,b',ge,last',ku,eq'⟩ := hy.walk path j
      exact ⟨g,p,dst,u,b',by omega,(fr.trans (f.weaken (by decide))).trans fu,last',sy.keep ku,
        (kept.trans ky).trans (.upper ku),.ok value,xb.trans (xd.trans (xe.trans (xy.trans eq')))⟩

theorem wordCall (repair : Correction P) (pending : Spec.Pending) (done : Action.Done Int)
    (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (val : Returned s m.data v)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.signedWord (s.put .X30 next.toUInt64.toBitVec)))
    (enough : need + 381 ≤ gas) (reserve : 2000000 ≤ need)
    (cont : ∀ {t u} {z : Int16} {g}, Top w env shadow r loc lines last dst st n xs next t u →
      t.get .X17 = BitVec.ofNat 64 z.toUInt16.toNat → need ≤ g →
      Matches (Related P) (done env (env.state w pending) z.toInt)
        (Console.cycle .terminal g (.running none u)))
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env v.integer done)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 381
  obtain ⟨g,q,final,t,u,le,fr,last',sp,kept,out,run⟩ := callWord h.machine (Space.live h)
    (by have := h.depth;omega) val bl j plain
  rw [run,integer_eq]
  cases eq : integer v with
  | error err =>
    rw [eq] at out
    cases out
    exact (kept.active h.active fr last' sp).fail repair err pending (by omega)
  | ok z =>
    rw [eq] at out
    cases out with
    | ok value => exact cont (Calls.recover h fr last' sp kept) value (by omega)

end Coercion
end GWBasic.Proofs.Text.Expression
