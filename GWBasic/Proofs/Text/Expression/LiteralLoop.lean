import GWBasic.Proofs.Text.Expression.LiteralCopy

/-! Copy the literal bytes in order, preserving earlier temporary
slots and leaving the cursor just before the delimiter. -/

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

namespace Literal

open Temps (At Count Kept ptr start)
open High (Mapped HasByte writeByte)
open ImageIndex (opcode)
open Interactive.Entry.Store (Text Printable)
open Interactive.Entry (read_put afterSpaces leading compared compared_eq compared_ge)
open Control.Reference (keep)
open Control.Path (nextRegs exec more)

variable {e f : MachineData} {i p q : Word} {b : UInt8}
  {cs : List Char} {closed : Bool} {bs : List UInt8}


theorem loop {pre : List Char} (h : At (n+1) textpc%L.literalCharacter s m) (small : n < 256)
    (slot : Slot n s) (cur : Cursor last (b::(charBytes cs ++ bs)) s) (print : Text cs)
    (inside : ∀ c ∈ cs, c ≠ '"') (copied : Copied m.data n pre)
    (len : pre.length + cs.length < 256) (count : s.get .X19 = .ofNat 64 pre.length) (gas : Nat) :
    ∃ t u v, Frame s t copyRegs ∧ At (n+1) textpc%L.literalCharacter t u ∧
      Kept n m.data u.data ∧ Cursor last (v::bs) t ∧
      Copied u.data n (pre ++ cs) ∧ t.get .X19 = .ofNat 64 (pre ++ cs).length ∧
      Console.cycle .terminal (gas+cs.length*10) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  induction cs generalizing s m b pre with
  | nil =>
    rw [List.append_nil]
    exact ⟨s,m,b,.refl,h,.upper (.refl _),cur,copied,count,rfl⟩
  | cons c cs ih =>
    rw [List.length_cons] at len
    obtain ⟨a,p,fa,atA,ka,here,written,added,first⟩ := one h small slot
      (bs := charBytes cs ++ bs) cur (print c (by simp)) (inside c (by simp)) copied
      (by omega) count (gas+cs.length*10)
    obtain ⟨t,u,v,ft,atT,kt,last,rest,total,second⟩ := ih atA (slot.keep fa) here print.tail
      (fun d hd => inside d (by simp [hd])) written (by simp;omega) (by simpa using added)
    rw [List.append_assoc,List.singleton_append] at rest total
    rw [List.length_cons,Nat.succ_mul,←Nat.add_assoc]
    exact ⟨t,u,v,fa.trans ft,atT,ka.trans kt,last,rest,total,first.trans second⟩

abbrev beginRegs : List XReg := [.X30,.X0,.X16,.X17,.X15,.X19]

theorem startCopy (h : At n textpc%L.literalString s m) (small : n < 256) (gas : Nat) :
    ∃ t u, Frame s t beginRegs ∧ At (n+1) textpc%L.literalCharacter t u ∧
      Kept n m.data u.data ∧ Slot n t ∧ t.get .X19 = 0 ∧
      Console.cycle .terminal (gas+12) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,h1,k1,x1⟩ := h.step (textstep%L.literalString s) (gas+11)
  obtain ⟨v,p,fr,h2,idx,base,tag,_,k2,x2⟩ := Temps.allocate h1 small (gas+1)
  have link : CPU.returnPC (s.put .X30 textpc%L.literalString_4) .X30 = textpc%L.literalString_4 := by
    simp [CPU.returnPC,get_put];rfl
  rw [link] at h2
  obtain ⟨u,h3,k3,x3⟩ := h2.step (textstep%L.literalString_4 v) gas
  have slot : Slot n v := ⟨tag,idx,base⟩
  have first : Frame s (s.put .X30 textpc%L.literalString_4) beginRegs := Frame.refl.put (by decide)
  refine ⟨_,u,(first.trans (fr.weaken (by decide))).put (by decide),h3,
    ((Kept.upper k1).trans k2).trans (.upper k3),slot.keep (rs := [.X19])
      (Frame.refl.put (by decide)),by simp [get_put],(x1.trans x2).trans x3⟩

end Literal


end GWBasic.Proofs.Text.Expression
