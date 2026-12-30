import GWBasic.Proofs.Text.Expression.LiteralLoop
import GWBasic.Proofs.Text.Expression.Skip

/-! A closing double quote advances X4 once more. A terminator
leaves X4 on the terminating zero. Both routes set the length byte
before skipping spaces. -/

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


theorem close (h : At n textpc%L.literalCharacter s m)
    (cur : Cursor last (b::packed (ending closed ys)) s)
    (terminal : closed = false → ys = []) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t advanceRegs ∧ At n textpc%L.literalEnd t u ∧
      PointerAt last (packed ys) t ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal g (.running none u) := by
  cases closed with
  | false =>
    obtain rfl := terminal rfl
    obtain ⟨t,u,fr,last,here,upper,eq⟩ := read (bs := []) h cur (gas+3)
    rw [ite_eq_left (by rfl)] at last
    exact ⟨_,t,u,by omega,fr,last,⟨here.fits,here.size,here.data,here.ptr⟩,upper,eq⟩
  | true =>
    obtain ⟨a,v,fr,h1,here,upper,eq⟩ := read (bs := 34::packed ys) h cur (gas+3)
    rw [ite_eq_right (by exact nofun)] at h1
    let d := compared a .X1 34
    have test : d.equal = true := by
      unfold d
      rw [compared_eq,here.head];rfl
    let t := d.put .X4 (d.get .X4 + 1)
    have path : exec 3 textpc%L.literalCharacter_12 a = exec 0 textpc%L.literalEnd t := by
      rw [more (textstep%L.literalCharacter_12 a),more (textstep%L.literalCharacter_16 d),
        ite_eq_left test,more (textstep%L.literalClose d)]
    obtain ⟨u,last,k,step⟩ := h1.path path gas
    exact ⟨gas,t,u,by omega,fr.cmp.put (by decide),last,
      PointerAt.drop (here.keep Frame.refl.cmp),upper.trans k,eq.trans step⟩

theorem setLength (h : At (n+1) textpc%L.literalEnd s m)
    (small : n < 256) (slot : Slot n s) (copy : Copied m.data n cs)
    (len : cs.length < 256) (count : s.get .X19 = .ofNat 64 cs.length)
    (bytes : Text cs) (gas : Nat) :
    ∃ u, At (n+1) textpc%L.literalEnd_4 s u ∧ Kept n m.data u.data ∧
      StringAt u.data (.ofNat 64 n) (String.ofList cs) ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have eq : CPU.byte (s.get .X19) = cs.length.toUInt8 := by
    rw [count]
    unfold CPU.byte
    simp [Nat.toUInt8];rfl
  obtain ⟨u,after,length,k,other,run⟩ := h.field (j := 0) small (by decide) slot.base .X19 eq gas
  have copied := copy.finish small len other
  refine ⟨u,after,k,⟨by rw [BitVec.toNat_ofNat];omega,by simpa using len,?_,?_,?_⟩,run⟩
  · intro c mem;rw [String.toList_ofList] at mem
    have := (bytes c mem).2;omega
  · simp only [String.length_ofList]
    simpa [HasByte,ptr,address] using length
  · intro j bound
    simp only [Variables.chars,String.toList_ofList,List.length_map] at bound
    simp only [Variables.chars,String.toList_ofList,List.getElem_map]
    exact copied j bound

end Literal


end GWBasic.Proofs.Text.Expression
