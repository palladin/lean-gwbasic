import GWBasic.Proofs.Text.Expression.LiteralEnd
import GWBasic.Proofs.Text.Expression.Finish

/-! A freshly allocated literal returns a valid string at atomReady.
The charge includes both the bytes copied and any trailing spaces. -/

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


abbrev resultRegs : List XReg := beginRegs ++ copyRegs ++ nextRegs

theorem packedText (cs : List Char) (closed : Bool) (ys : Code) :
    packed (quote :: text cs closed ys) = 34 :: (charBytes cs ++ packed (ending closed ys)) := by
  suffices packed (text cs closed ys) = charBytes cs ++ packed (ending closed ys) from congrArg (34 :: ·) this
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (c.toNat.toUInt8 :: ·) ih

theorem complete (h : At (n+1) textpc%L.literalEnd s m) (small : n < 256)
    (slot : Slot n s) (copy : Copied m.data n cs) (len : cs.length < 256)
    (count : s.get .X19 = .ofNat 64 cs.length) (bytes : Text cs)
    (valid : Tokens ys) (ptr : PointerAt last (packed ys) s)
    (gas : Nat) :
    ∃ t u, Frame s t nextRegs ∧ At (n+1) textpc%L.atomReady t u ∧ Kept n m.data u.data ∧
      Cursor last (packed (spaces ys)) t ∧ ValueAt n (n+1) t u.data (.str (String.ofList cs)) ∧
      Console.cycle .terminal (gas+8+leading (packed ys)*5) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  obtain ⟨v,h1,k1,string,x1⟩ := setLength h small slot copy len count bytes (gas+1+6+leading (packed ys)*5)
  obtain ⟨t,z,fr,h2,here,k2,x2⟩ := h1.skip (dst := textpc%L.literalEnd_8) valid ptr
    (textstep%L.literalEnd_4 s) (gas+1)
  obtain ⟨u,h3,k3,x3⟩ := h2.step (textstep%L.literalEnd_8 t) gas
  have final := slot.keep fr
  have ret : Returned t u.data (.str (String.ofList cs)) := by
    apply Returned.str final.tag
    rw [final.idx]
    exact string.keep (k2.trans k3)
  refine ⟨t,u,fr,h3,k1.trans (.upper (k2.trans k3)),here,
    ⟨ret,fun _ _ => by rw [final.idx,BitVec.toNat_ofNat];omega⟩,?_⟩
  rw [show gas+8+leading (packed ys)*5 = gas+1+6+leading (packed ys)*5+1 by omega]
  exact (x1.trans x2).trans x3

theorem run (h : At n textpc%L.literalString s m)
    (legal : Span cs closed ys) (valid : Tokens ys)
    (cur : Cursor last (packed (quote :: text cs closed ys)) s)
    (small : n < 256) (len : cs.length < 256)
    (pay : need + 26 + cs.length*10 + leading (packed ys)*5 ≤ gas) :
    ∃ g t u, need ≤ g ∧ Frame s t resultRegs ∧ At (n+1) textpc%L.atomReady t u ∧
      Kept n m.data u.data ∧ Cursor last (packed (spaces ys)) t ∧
      ValueAt n (n+1) t u.data (.str (String.ofList cs)) ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  rw [packedText] at cur
  obtain ⟨first,rfl⟩ := splitGas gas 12
  obtain ⟨a,p,fa,h1,k1,slot,count,x1⟩ := startCopy h small first
  obtain ⟨second,rfl⟩ := splitGas first (cs.length*10)
  obtain ⟨d,q,b,fd,h2,k2,here,copy,size,x2⟩ := loop (pre := []) h1 small slot (keep cur fa)
    legal.printable legal.inside (by simp [Copied]) (by simpa) count second
  obtain ⟨third,rfl⟩ := splitGas second 6
  obtain ⟨j,e,v,le,fe,h3,ptr,k3,x3⟩ := close h2 here legal.final third
  have frame : Frame a e copyRegs := fd.trans (fe.weaken (by decide))
  have reg : e.get .X19 = .ofNat 64 cs.length := (fe.reg _ (by decide)).trans size
  obtain ⟨g,rfl⟩ := splitGas j (8+leading (packed ys)*5)
  obtain ⟨t,u,ft,h4,k4,tail,val,x4⟩ := complete h3 small (slot.keep frame)
    (Copied.keep (cs := cs) copy small len k3) len reg legal.printable valid ptr g
  rw [←Nat.add_assoc] at x3
  have all : Frame s t resultRegs :=
    ((fa.weaken (by decide)).trans (frame.weaken (by decide))).trans (ft.weaken (by decide))
  exact ⟨g,t,u,by omega,all,h4,((k1.trans k2).trans (.upper k3)).trans k4,tail,val,
    ((x1.trans x2).trans x3).trans x4⟩

end Literal


end GWBasic.Proofs.Text.Expression
