import GWBasic.Proofs.Text.Expression.Coercion.Signed

/-! The signedWord subroutine saves its caller's link, checks integer conversion and then applies the 16-bit mask. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Coercion

open Calls (Link Slot Space)
open Interactive.Entry.Packed (width)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended.Conversion (convert checkValue exitPC Stage Checked)
open Spec (Diagnostic Value)
variable {p q cap j : Nat} {next target : Int64} {x : Value} {z : Int16}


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
