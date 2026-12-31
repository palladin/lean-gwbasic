import GWBasic.Proofs.Text.Expression.Binary.Strings.Lengths

namespace GWBasic.Proofs.Text.Expression.Binary.Strings

open Core AArch64 Interactive
open Interactive.Entry (located)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Kept)
open Spec (Relation Code)
open Spec.Expression (Infix)
open High (HasByte writeByte)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {p q : Word} {b : UInt8} {x y : String} {op : Infix}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {rel : Relation}

/-! Dispatch strings by the stored operator byte. Concatenation and six relations are the only successful cases. -/

section
open Interactive.Entry hiding exec more

private theorem more {t : CPU.State} {pc dst : Int64} {gas : Nat} {s : CPU.State}
    (step : Block.atInstruction pc s = .ok (.internal,located dst t))
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) : exec (gas+1) pc s = exec gas dst t :=
  silent step (by simp [Control.Path.region,plain])

verify_text L.stringLeft_28 .. L.stringLeft_64

private def tests : List Test.Case := [
  ⟨.eq,43,textpc%L.concatenate⟩,
  ⟨.lt,60,textpc%L.typeMismatch⟩,
  ⟨.lt,63,textpc%L.stringRelation⟩,
  ⟨.lt,121,textpc%L.typeMismatch⟩,
  ⟨.ge,124,textpc%L.typeMismatch⟩]

private theorem branches : Test.Checks exec .X8 textpc%L.stringRelation textpc%L.stringLeft_28 tests := by
  text_chain L.stringLeft_28 to L.stringRelation

def route : Infix → Int64
  | .arithmetic .plus => textpc%L.concatenate
  | .arithmetic (.test _) => textpc%L.stringRelation
  | _ => textpc%L.typeMismatch

theorem target (op : Infix) :
    Test.select textpc%L.stringRelation (CPU.widen (byte op)) tests = route op := by
  cases op with
  | arithmetic op => cases op <;> first | decide +kernel | rename_i rel; cases rel <;> decide +kernel
  | _ => decide +kernel

theorem select (h : Top w env shadow r loc lines last dst st n xs textpc%L.stringLeft_8 s m)
    (lhs : ValueAt st.floor a s m.data (.str x)) (rhs : Right a n s m.data (.str y))
    (tag : s.get .X8 = CPU.widen (byte op)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs (route op) t u ∧
      Pair st.floor n t u.data x y ∧ t.get .X8 = CPU.widen (byte op) ∧
      Console.cycle .terminal (gas+15) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨c,b,before,vals,opCode,first⟩ := lengths h lhs rhs tag (gas+10)
  obtain ⟨t,fr,path⟩ := Path.test branches c
  rw [opCode,target] at path
  obtain ⟨g,u,le,atEnd,upper,second⟩ := before.machine.walk path gas
  exact ⟨g,t,u,le,before.move fr atEnd upper,vals.keep fr upper,(fr.reg _ (by decide)).trans opCode,
    first.trans second⟩

end

/-! A string append fills its destination backwards. The first i bytes of the right string still need copying. -/

def cell (p : Word) (i : Nat) := address p + BitVec.ofNat 64 i

theorem cell_pos (small : p.toNat < 256) (bound : i < 256) :
    (cell p i).toNat = 73728 + p.toNat*256 + i := by
  rw [cell,BitVec.toNat_add,address_eq small,BitVec.toNat_ofNat]
  omega

structure Layout (p q : Word) (x y : String) : Prop where
  separate : p.toNat < q.toNat
  right : q.toNat < 256
  short : x.length + y.length < 256
  bytes : ∀ c ∈ (x++y).toList, c.toNat ≤ 255

theorem Layout.small (l : Layout p q x y) : p.toNat < 256 := Nat.lt_trans l.separate l.right

structure Fill (d : MachineData) (p q : Word) (x y : String) (i : Nat) : Prop where
  layout : Layout p q x y
  remaining : i ≤ y.length
  len : HasByte d (address p) (x.length+y.length).toUInt8
  before : ∀ j (h : j < (Variables.chars x).length),
    HasByte d (cell p (j+1)) (Variables.chars x)[j]
  after : ∀ j (h : j < (Variables.chars y).length), i ≤ j →
    HasByte d (cell p (x.length+(j+1))) (Variables.chars y)[j]
  src : ∀ j (h : j < (Variables.chars y).length),
    HasByte d (cell q (j+1)) (Variables.chars y)[j]

theorem length_chars (s : String) : (Variables.chars s).length = s.length := by
  simp [Variables.chars,String.length_toList]

theorem Fill.finish (fill : Fill d p q x y 0) : StringAt d p (x++y) := by
  have len := length_chars x
  refine ⟨fill.layout.small,by simpa using fill.layout.short,fill.layout.bytes,?_,?_⟩
  · rw [String.length_append];exact fill.len
  intro j hj
  have eq : Variables.chars (x++y) = Variables.chars x ++ Variables.chars y := by
    simp [Variables.chars]
  rw [List.getElem_of_eq eq]
  by_cases previous : j < (Variables.chars x).length
  · rw [List.getElem_append_left previous];exact fill.before j previous
  · rw [List.getElem_append_right (by omega)]
    have endPos : j - (Variables.chars x).length < (Variables.chars y).length := by
      rw [eq,List.length_append] at hj;omega
    have read := fill.after _ endPos (Nat.zero_le _)
    rw [show x.length + (j - (Variables.chars x).length + 1) = j+1 by omega] at read
    exact read

/-! The length store and every byte store retain all the source data and the suffix already copied. -/

theorem apart {p' : Word} {v : UInt8} (h : HasByte d (cell q j) b)
    (small : q.toNat < 256) (bound : j < 256) (sep : p'.toNat ≠ (cell q j).toNat) :
    HasByte (writeByte d p' v) (cell q j) b := by
  have pos := cell_pos small bound
  unfold HasByte
  rw [High.apart _ _ 1 (by omega) (by omega)]
  exact h

theorem different {v : UInt8} (h : HasByte d (cell q j) b)
    (l : Layout p q x y) (bound : j < 256) (idx : i < 256) :
    HasByte (writeByte d (cell p i) v) (cell q j) b := by
  apply apart h l.right bound
  rw [cell_pos l.small idx,cell_pos l.right bound]
  have := l.separate
  omega

theorem Fill.start (left : StringAt d p x) (right : StringAt d q y)
    (lt : p.toNat < q.toNat) (fit : x.length + y.length < 256) :
    Fill (writeByte d (address p) (x.length+y.length).toUInt8) p q x y y.length := by
  have l : Layout p q x y := by
    refine ⟨lt,right.slot,fit,?_⟩
    intro c mem
    rw [String.toList_append,List.mem_append] at mem
    exact mem.elim (left.bytes c) (right.bytes c)
  refine ⟨l,Nat.le_refl _,High.getByte _ _ _,?_,?_,?_⟩
  · intro j hj
    have le := hj
    rw [length_chars] at le
    apply apart (left.chars j hj) l.small (by omega)
    rw [cell_pos l.small (by omega),address_eq l.small];omega
  · intro j hj ge
    rw [length_chars] at hj;omega
  · intro j hj
    have le := hj
    rw [length_chars] at le
    apply apart (right.chars j hj) l.right (by omega)
    rw [cell_pos l.right (by omega),address_eq l.small];omega

theorem Fill.step (h : Fill d p q x y (i+1)) (bound : i < (Variables.chars y).length) :
    Fill (writeByte d (cell p (x.length+(i+1))) (Variables.chars y)[i]) p q x y i := by
  have l := h.layout
  have small := l.small
  have fit := l.short
  have remain := h.remaining
  have idx : x.length+(i+1) < 256 := by omega
  refine ⟨l,by omega,?_,?_,?_,?_⟩
  · have a := cell_pos small idx
    have := address_eq small
    unfold HasByte;rw [High.apart _ _ _ (by omega) (by omega)]
    exact h.len
  · intro j hj
    have le := hj
    rw [length_chars] at le
    apply apart (h.before j hj) small (by omega)
    rw [cell_pos small idx,cell_pos small (by omega)];omega
  · intro j hj ge
    rcases Nat.eq_or_lt_of_le ge with rfl|lt
    · exact High.getByte _ _ _
    have le := hj
    rw [length_chars] at le
    apply apart (h.after j hj lt) small (by omega)
    rw [cell_pos small idx,cell_pos small (by omega)];omega
  · intro j hj
    have le := hj
    rw [length_chars] at le
    exact different (h.src j hj) l (by omega) idx

/-! The copy loop keeps both slot addresses in registers and decreases the remaining byte count in X22. -/

theorem keepCell (read : HasByte d (cell p i) b) (small : p.toNat < 256)
    (bound : i < 256) (upper : CPU.PreservesUpper d e) : HasByte e (cell p i) b := by
  have pos := cell_pos small bound
  unfold HasByte
  rw [upper.memory _ _ (by omega) (by omega)]
  exact read

theorem Fill.keep (h : Fill d p q x y i) (upper : CPU.PreservesUpper d e) : Fill e p q x y i := by
  have small := h.layout.small
  have right := h.layout.right
  have fit := h.layout.short
  refine ⟨h.layout,h.remaining,?_,?_,?_,?_⟩
  · have := address_eq small
    unfold HasByte;rw [upper.memory _ _ (by omega) (by omega)];exact h.len
  · intro j hj
    apply keepCell (h.before j hj) small _ upper
    rw [length_chars] at hj;omega
  · intro j hj ge
    apply keepCell (h.after j hj ge) small _ upper
    rw [length_chars] at hj;omega
  · intro j hj
    apply keepCell (h.src j hj) right _ upper
    rw [length_chars] at hj;omega

structure Registers (s : CPU.State) (p q : Word) (x : String) (i : Nat) : Prop where
  dest : s.get .X19 = cell p x.length
  src : s.get .X20 = address q
  count : s.get .X22 = .ofNat 64 i

theorem indexedLoad {r base off : XReg} (h : At n pc s m) (addr : s.get base + s.get off = p)
    (read : HasByte m.data p b) (gas : Nat)
    (ins : opcode pc = ⟨.W32,.LDRB r (Temps.indexed base off)⟩ := by rfl)
    (ok : AArch64.ordinary r := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put r (CPU.widen b)) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  apply h.assign _ gas ok bound valid (by rw [ins];exact nofun)
  rw [ins]
  exact Temps.loadIndexed (h.rep.state.data.pc s.pc) r base off addr read

theorem store (h : At n textpc%L.copyOperand_8 s m) (regs : Registers s p q x (i+1))
    (fill : Fill m.data p q x y (i+1)) (bound : i < (Variables.chars y).length)
    (val : CPU.byte (s.get .X0) = (Variables.chars y)[i]) (gas : Nat) :
    ∃ u, At n textpc%L.copyOperand_12 s u ∧ Kept p.toNat m.data u.data ∧ Fill u.data p q x y i ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have small := fill.layout.small
  have limit : x.length+(i+1) < 256 := by have := fill.layout.short;have := fill.remaining;omega
  have pos := cell_pos small limit
  let addr := cell p (x.length+(i+1))
  have hi : addr.toNat < 139264 := by unfold addr;omega
  have lo : Temps.start p.toNat ≤ addr.toNat := by unfold addr Temps.start;omega
  have mapped := h.area.mapped addr (by unfold Temps.start at lo;omega) hi
  have ptr : s.get .X19 + s.get .X22 = addr := by
    rw [regs.dest,regs.count]
    simp only [addr,cell,BitVec.ofNat_add,BitVec.add_assoc]
  have act := Temps.storeIndexed (pc := textpc%L.copyOperand_8) (h.rep.state.data.pc s.pc)
    .X0 .X19 .X22 ptr val mapped
  obtain ⟨after,kept,eq⟩ := h.save lo hi act gas
  exact ⟨_,after,kept,fill.step bound,eq⟩

end GWBasic.Proofs.Text.Expression.Binary.Strings
