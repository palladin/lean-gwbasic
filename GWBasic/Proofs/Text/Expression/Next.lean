import GWBasic.Proofs.Text.Expression.KeyResult
import GWBasic.Proofs.Text.Expression.Slot
import GWBasic.Proofs.Text.Control.NextChar

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live Tokens)
open Interactive.Entry (Frame located get_put)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Flow (packed head)
open Statement (Fragment Cursor)
open Spec (Code spaces)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs : Code} {last : Nat}

namespace Temps

open High (HasByte)

variable {e : MachineData} {i p : Word} {n a : Nat} {b : UInt8}

/-! Restore the caller's workspace from the allocator's memory
guarantee, including all earlier string operands. -/

theorem Area.live {sp} (h : Active w env shadow loc lines pc s m sp) (count : Count m.data n) :
    Area m.data n := by
  refine ⟨h.here.base,count,?_⟩
  intro p lo hi
  exact h.saved.persistent.mapped p (by unfold StableRange;omega)

theorem Kept.string {str : String} (h : Kept n d e) (before : i.toNat < n) (slot : StringAt d i str) :
    StringAt e i str := by
  have pos := address_eq slot.slot
  have le := slot.slot
  refine ⟨le,slot.short,slot.bytes,?_,?_⟩
  · rw [h.memory _ _ (by omega) (by omega) (by omega) (by unfold start;omega)]
    exact slot.length
  · intro j bound
    have size : j < str.length := by simpa [Variables.chars,String.length_toList] using bound
    have limit := slot.short
    have addr : (address i + BitVec.ofNat 64 (j+1)).toNat = (address i).toNat + (j+1) := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega
    rw [h.memory _ _ (by omega) (by omega) (by omega) (by unfold start;omega)]
    exact slot.chars j bound

theorem Kept.persistent (h : Kept n d e) (area : Area e a) (pers : Persistent env d) :
    Persistent env e := by
  refine ⟨⟨_,area.count⟩,?_,?_,?_,?_⟩
  · intro p range
    by_cases inSlot : 73728 ≤ p.toNat ∧ p.toNat < 139264
    · exact area.mapped _ inSlot.1 inSlot.2
    obtain ⟨x,old⟩ := pers.mapped _ range
    rcases range with ⟨lo,hi,out,_⟩
    exact ⟨x,(h.memory p 1 lo hi (by omega) (by unfold start;omega)).trans old⟩
  · obtain ⟨le,unique,count,ls,permutation,slots⟩ := pers.guest
    refine ⟨le,unique,(h.memory _ _ (by decide) (by decide) (by decide) (.inl
      (by change 66032 + 8 ≤ start n;unfold start;omega))).trans count,ls,permutation,?_⟩
    intro j lt
    have bound := permutation.length_eq
    obtain ⟨fit,read⟩ := slots j lt
    refine ⟨fit,?_⟩
    rw [h.memory _ _ (by rw [BitVec.toNat_ofNat];omega) (by rw [BitVec.toNat_ofNat];omega)
      (by rw [BitVec.toNat_ofNat];omega) (.inr (by rw [BitVec.toNat_ofNat];omega)),
      h.memory _ _ (by rw [BitVec.toNat_ofNat];omega) (by rw [BitVec.toNat_ofNat];omega)
      (by rw [BitVec.toNat_ofNat];omega) (.inr (by rw [BitVec.toNat_ofNat];omega))]
    exact read
  · have eq := h.memory 65960 8 (by decide) (by decide) (by decide)
      (.inl (by change 65960 + 8 ≤ start n;unfold start;omega))
    exact pers.width.imp (fun a => ⟨a.1,eq.trans a.2⟩) (fun a => ⟨a.1,eq.trans a.2⟩)
  · exact (h.memory 65968 8 (by decide) (by decide) (by decide)
      (.inl (by change 65968 + 8 ≤ start n;unfold start;omega))).trans pers.bar

theorem Kept.active {sp} {rs : List XReg} (h : Kept n m.data u.data)
    (fr : Frame s t rs) (before : Active w env shadow loc lines pc s m sp) (after : At a dst t u)
    (curr : XReg.X9 ∉ rs := by decide) (last' : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (base : XReg.X10 ∉ rs := by decide) (column : XReg.X13 ∉ rs := by decide) :
    Active w env shadow loc lines dst t u sp := by
  have limit := (fr.reg _ last').trans before.limit
  have mem := before.saved
  have vars : Variables env t u.data := mem.variables.keep
    (fun _ _ _ => by rw [CPU.State.read,fr.mem];rfl)
    (h.memory 65952 8 (by decide) (by decide) (by decide) (.inl
      (by change 65952 + 8 ≤ start n;unfold start;omega)))
    (h.memory 65976 8 (by decide) (by decide) (by decide) (.inl
      (by change 65976 + 8 ≤ start n;unfold start;omega)))
  have live : Live w env shadow dst t u sp :=
    ⟨⟨mem.table,mem.cells,mem.fits,h.persistent after.area mem.persistent,vars⟩,
      Interactive.Entry.transfer before.stored fr.mem (fr.reg _ curr)
        (by rw [←Interactive.program_size];exact limit),
      limit,⟨after.rep,after.area.base,h.stack.trans before.here.stack,
        (h.memory 65936 8 (by decide) (by decide) (by decide)
          (.inl (by change 65936 + 8 ≤ start n;unfold start;omega))).trans before.here.slot,
        ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩⟩
  exact before.keep fr live mode number base column

def keyText : Option UInt8 → String
  | none => ""
  | some b => String.singleton (Char.ofNat b.toNat)

theorem Key.returned {r : Option UInt8} (key : Key n r s d) (small : n < 256) :
    Returned s d (.str (keyText r)) := by
  apply Returned.str key.tag
  rw [key.idx]
  refine ⟨by rw [BitVec.toNat_ofNat];omega,?_,?_,?_,?_⟩
  · cases r <;> simp [keyText]
  · intro c mem
    cases r with
    | none => contradiction
    | some b =>
      simp [keyText] at mem
      subst c
      rw [Interactive.Entry.Reader.char_code];have := b.toNat_lt;omega
  · cases r <;> simpa [keyText,len,HasByte,ptr,address] using key.length
  · intro j lt
    cases r with
    | none => contradiction
    | some b =>
      simp [Variables.chars,keyText] at lt
      have : j = 0 := by omega
      subst j
      simpa [Variables.chars,keyText,Interactive.Entry.Reader.char_code,HasByte,ptr,address] using key.byte b rfl

/-! Skipping source bytes inside the expression evaluator, including
a nested argument where the physical SP lies below the prompt SP. -/

open Interactive.Entry (leading compared compared_eq)
open Control.Path (nextRegs exec more)
open ImageIndex (pollPC)

theorem At.path {cost : Nat} (h : At n pc s m)
    (path : exec cost pc s = exec 0 dst t) (gas : Nat) :
    ∃ b, At n dst t b ∧ CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+cost) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨b,rep,kept,same⟩ := Block.silent h.rep path gas
  exact ⟨b,⟨rep,h.area.upper kept⟩,kept,same⟩

def skipCost (xs : Code) := 7 + leading (packed xs)*5

theorem At.next (h : At n pc s m) (valid : Tokens xs) (cur : Cursor last (b::packed xs) s)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (ordinary : pc ≠ pollPC := by decide +kernel) :
    ∃ t u, Frame s t nextRegs ∧ At n dst t u ∧ Cursor last (packed (spaces xs)) t ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+skipCost xs) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  have fr : Frame s a [.X30] := Frame.refl.put (by decide)
  have link : CPU.returnPC a .X30 = dst := by unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl]
  obtain ⟨t,keep,last,run⟩ := Control.Path.nextChar (Control.Reference.keep cur fr) 0
  rw [link] at run
  rw [valid.bytes] at last
  have all : Frame s t nextRegs := (fr.weaken (by decide)).trans (keep.weaken (by decide))
  have path := (more (gas := 0+5+leading (packed xs)*5+1) bl
    (by simp [Control.Path.region,ordinary])).trans run
  obtain ⟨u,after,k,same⟩ := h.path path gas
  rw [show 0+5+leading (packed xs)*5+1+1 = skipCost xs by unfold skipCost;omega] at same
  exact ⟨t,u,all,after,last,k,same⟩

theorem At.prefix (h : At n textpc%L.keyFunction s m) (valid : Tokens xs)
    (cur : Cursor last (209::packed xs) s) (gas : Nat) :
    ∃ t u, Frame s t nextRegs ∧ At n (if head (spaces xs) = 36 then textpc%L.keyFunction_12
        else textpc%L.syntax) t u ∧ Cursor last (packed (spaces xs)) t ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2+skipCost xs) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  obtain ⟨t,u,fr,h1,ptr',upper,path⟩ := h.next (dst := textpc%L.keyFunction_4) valid cur
    (textstep%L.keyFunction s) (gas+2)
  let a := compared t .X1 36
  have test : a.equal = true ↔ head (spaces xs) = 36 := by
    unfold a
    rw [compared_eq,beq_iff_eq,ptr'.head]
    exact (by decide +kernel : ∀ b : UInt8, CPU.widen b = 36 ↔ b = 36) _
  obtain ⟨v,h2,k1,x1⟩ := h1.step (textstep%L.keyFunction_4 t) (gas+1)
  obtain ⟨y,h3,k2,x2⟩ := h2.step (textstep%L.keyFunction_8 a) gas
  refine ⟨a,y,fr.cmp,?_,ptr'.keep (Frame.refl (rs := [])).cmp,
    (upper.trans k1).trans k2,path.trans (x1.trans x2)⟩
  by_cases eq : head (spaces xs) = 36
  · rw [ite_eq_left eq]
    simpa only [test.mpr eq,Bool.not_true,Bool.false_eq_true,↓reduceIte] using h3
  · rw [ite_eq_right eq]
    simpa only [Bool.eq_false_iff.mpr (mt test.mp eq),Bool.not_false,↓reduceIte] using h3

end Temps
end GWBasic.Proofs.Text.Expression
