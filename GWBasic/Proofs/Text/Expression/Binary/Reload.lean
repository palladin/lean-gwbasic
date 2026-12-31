import GWBasic.Proofs.Text.Expression.Binary.Payload
import GWBasic.Proofs.Text.Expression.Binary.Order
import GWBasic.Proofs.Interactive.Addition.Operands
import GWBasic.Proofs.Text.ReadNumber
import GWBasic.Proofs.Interactive.Conversion.Storage

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Flow (head size)
open Statement (Fragment)
open Spec (Code Token Datum)
open Temps (At)
open Control.Reference (keep)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs : Code} {last : Nat} {a n : Nat} {c : Char} {v : Datum} {k : Success}
  {st : Stack} {b : UInt8}

namespace Binary

open Spec.Expression (Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)
open Interactive.Entry (compared compared_eq)
open Control.Path (exec)
open Control.Path renaming more → silent
open Interactive.Entry.Packed (width)

variable {op : Infix} {x y : Token} {i : Nat} {word : Word} {left right : Datum}

/-! An operand ends when the next operation has a lower or equal precedence.
The saved priority then selects sumReduce for every type of operand. -/

theorem reduce (h : Top w env shadow r loc lines last dst (save st left word a op) n xs
      textpc%L.atomReady s m)
    (val : ValueAt a n s m.data right) (done : Finished (rank op + 1) xs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst (save st left word a op) n xs
      textpc%L.sumReduce t u ∧ ValueAt a n t u.data right ∧
      Console.cycle .terminal (gas+45) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨q,b,before,ret,tag,x⟩ := Stack.peek h val (gas+38)
  have rg := range op
  obtain ⟨c,fr,start⟩ := Stack.pendingPath tag (by omega)
  rw [ite_eq_left rg] at start
  obtain ⟨t,ft,_,run⟩ := Incoming.decideNext (b := head xs) ((fr.reg _ (by decide)).trans before.cursor.head)
    ((fr.reg _ (by decide)).trans tag)
  rw [weaker (ch := head xs) rg done] at run
  obtain ⟨g,u,le,last,kept,y⟩ := before.machine.walk (start.add run) gas
  have frame := (fr.weaken (by decide)).trans ft
  exact ⟨g,t,u,le,before.move frame last kept,ret.keep frame kept,x.trans y⟩

/-! Keep the right operand in registers while the left operand is reloaded. -/

section
open Interactive.Entry.Arithmetic (Other)

inductive Right (a n : Nat) (s : CPU.State) (d : MachineData) : Datum → Prop where
  | num {z : Spec.Value} (held : Other s z) : Right a n s d (.num z)
  | str {str : String} (tag : s.get .X5 = 1) (slot : StringAt d (s.get .X16) str)
      (bound : a ≤ (s.get .X16).toNat ∧ (s.get .X16).toNat < n) :
      Right a n s d (.str str)

theorem Right.keep {rs : List XReg} {e : MachineData}
    (h : Right a n s d right) (fr : Frame s t rs) (upper : CPU.PreservesUpper d e)
    (same : ∀ r ∈ [XReg.X3,.X5,.X7,.X16], r ∉ rs := by decide) : Right a n t e right := by
  cases h with
  | num held => exact .num (held.frame fr same)
  | str tag slot bound =>
    apply Right.str ((fr.reg _ (same _ (by decide))).trans tag)
    · rw [fr.reg _ (same _ (by decide))]; exact slot.keep upper
    · rw [fr.reg _ (same _ (by decide))]; exact bound

verify_text L.sumReduce .. L.sumReduce_12

theorem park (val : ValueAt a n s d right) (gas : Nat) :
    ∃ t, exec (gas+4) textpc%L.sumReduce s = exec gas textpc%L.sumReduce_16 t ∧
      Frame s t [.X3,.X5,.X7,.X16] ∧ Right a n t d right := by
  rw [silent (textstep%L.sumReduce _),
    silent (textstep%L.sumReduce_4 _),
    silent (textstep%L.sumReduce_8 _),
    silent (textstep%L.sumReduce_12 _)]
  simp only [get_put,reduceCtorEq,ite_false]
  refine ⟨_,rfl,?_,?_⟩
  · keep_registers
  cases val.result with
  | str tag slot =>
    apply Right.str
    · simp [get_put,tag]
    · simp only [get_put,ite_true]; exact slot
    · simp only [get_put,ite_true]; exact val.slot _ rfl
  | @num v h =>
    refine .num ⟨?_,?_,?_,?_⟩
    · simp [get_put,h.1]
    · simp [get_put,h.width_eq]
    · intro non
      simp only [get_put,reduceCtorEq,ite_false,ite_true]
      cases v with
      | integer => exact False.elim (non rfl)
      | single | double => exact Interactive.Entry.Packed.Number.exponent h.2
    · simp only [get_put,ite_true]
      cases v with
      | integer => exact h.2.2
      | single | double => exact Interactive.Entry.Packed.Number.mantissa h.2

end

/-! The two bytes below the saved priority identify the operation and the width of the left operand. -/

section
open Interactive.Entry (read_put)

verify_text L.sumReduce_16 .. L.sumReduce_52

abbrev restoreRegs : List XReg := [.X6,.X8,.X15,.X19,.X27]

theorem readTags (pos : s.get .X6 = .ofNat 64 (n+count left+3))
    (size : s.read (.ofNat 64 (n+count left)) = (count left).toUInt8)
    (oper : s.read (.ofNat 64 (n+count left+1)) = byte op)
    (fit : n+count left+3 ≤ 65536) (gas : Nat) :
    ∃ t, exec (gas+8) textpc%L.sumReduce_16 s = exec gas textpc%L.sumReduce_48 t ∧
      Frame s t restoreRegs ∧ t.get .X6 = .ofNat 64 n ∧ t.get .X19 = .ofNat 64 n ∧
      t.get .X15 = .ofNat 64 (count left) ∧ t.get .X8 = CPU.widen (byte op) := by
  have two : s.get .X6 - 2 = .ofNat 64 (n+count left+1) := by
    rw [pos,show n+count left+3 = n+count left+1+2 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have one : BitVec.ofNat 64 (n+count left+1) - 1 = .ofNat 64 (n+count left) := by
    rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have code : CPU.widen (count left).toUInt8 = .ofNat 64 (count left) := by
    rw [Interactive.Entry.Packed.widen_nat]
    congr 1
    have := (sizes left 0).2
    simp [Nat.toUInt8]
    omega
  have back : BitVec.ofNat 64 (n+count left) - .ofNat 64 (count left) = .ofNat 64 n := by
    rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have fits : n+count left+1 < 65536 := by omega
  have fits' : n+count left < 65536 := by omega
  rw [silent (textstep%L.sumReduce_16 _),
    silent (textstep%L.sumReduce_20 _),
    silent (textstep%L.sumReduce_24 _),
    silent (textstep%L.sumReduce_28 _),
    silent (textstep%L.sumReduce_32 _),
    silent (textstep%L.sumReduce_36 _),
    silent (textstep%L.sumReduce_40 _),
    silent (textstep%L.sumReduce_44 _)]
  simp only [get_put,read_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    two,one,small_mask fits,small_mask fits',size,oper,code,back]
  refine ⟨_,rfl,?_,?_,?_,?_,?_⟩
  · keep_registers
  all_goals simp [get_put]

end

/-! The string case of readPacked reloads a one-byte slot number from the expression stack. -/

section
open Interactive.Entry.Packed (loadRegs)

verify_text L.readPacked .. L.readPacked_4
verify_text L.readPacked_12 .. L.readPacked_16

theorem widenByte (fit : word.toNat < 256) : CPU.widen (CPU.byte word) = word := by
  apply BitVec.eq_of_toNat_eq
  simp [CPU.widen,CPU.byte,Nat.mod_eq_of_lt fit]
  omega

theorem reloadString (h : At n textpc%L.readPacked s m) (code : s.get .X15 = 1)
    (pos : s.get .X19 = .ofNat 64 i) (fit : i < 65536)
    (saved : s.read (.ofNat 64 i) = CPU.byte word) (small : word.toNat < 256) (gas : Nat) :
    ∃ t u, Frame s t loadRegs ∧ t.get .X17 = word ∧ At n (CPU.returnPC s .X30) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let c := compared s .X15 1
  have eq : c.equal = true := by simp [c,compared_eq,code]
  have first := (silent (gas := 1) (textstep%L.readPacked s)).trans
    (silent (gas := 0) (textstep%L.readPacked_4 c))
  rw [eq,ite_eq_right (by decide : (!true) ≠ true)] at first
  obtain ⟨a,atA,ka,x⟩ := h.path first (gas+3)
  obtain ⟨b,atB,kb,y⟩ := lowLoad (off := .X19) (reg := .X17) (i := i) atA pos fit saved (gas+2)
  rw [widenByte small] at atB
  let q := c.put .X17 word
  let t := q.put .X19 (q.get .X19 + 1)
  have run := (silent (gas := 1) (textstep%L.readPacked_12 q)).trans
    (silent (gas := 0) (textstep%L.readPacked_16 t))
  obtain ⟨u,last,k,z⟩ := atB.path run gas
  have fr : Frame s t loadRegs := (Frame.refl.cmp.put (by decide)).put (by decide)
  refine ⟨t,u,fr,by simp [t,q,get_put],?_,ka.trans (kb.trans k),(x.trans y).trans z⟩
  have ret : CPU.returnPC t .X30 = CPU.returnPC s .X30 := by
    unfold CPU.returnPC;rw [fr.reg _ (by decide)]
  rw [ret] at last
  exact last

end

/-! Execute the call to readPacked for the saved operand, using the slot invariant for strings. -/

open Interactive.Entry.Packed (loadRegs)

theorem reload (h : At n textpc%L.sumReduce_48 s m)
    (len : s.get .X15 = .ofNat 64 (count left)) (pos : s.get .X19 = .ofNat 64 i)
    (fit : i + count left ≤ 65536) (buf : bytesAt s i (payload left word))
    (strings : ∀ str, left = .str str → StringAt m.data word str ∧ st.floor ≤ word.toNat ∧ word.toNat < a)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t (.X30 :: loadRegs) ∧ At n textpc%L.sumReduce_52 t u ∧
      CPU.PreservesUpper m.data u.data ∧ ValueAt st.floor a t u.data left ∧
      Console.cycle .terminal (gas+60) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,atB,kb,x⟩ := h.step (textstep%L.sumReduce_48 s) (gas+59)
  let q := s.put .X30 textpc%L.sumReduce_52
  have fr : Frame s q [.X30] := Frame.refl.put (by decide)
  have size := (fr.reg .X15 (by decide)).trans len
  have ptr := (fr.reg .X19 (by decide)).trans pos
  have data := buf.same fr.mem
  cases left with
  | num v =>
    obtain ⟨g,t,le,path,ft,_,held⟩ := Interactive.Entry.Scan.Extended.Packed.readNumber
      (s := s) (v := storageValue v) gas textpc%L.sumReduce_52
      (by rw [storageValue_kind];exact fit) (by rw [storageValue_kind];exact len) pos buf
    have final : Interactive.Entry.Scan.Extended.region.cut textpc%L.sumReduce_52 = true := by decide +kernel
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := Interactive.Entry.Scan.Extended.region)
      atB.rep (path.trans (Block.exit final g t))
    exact ⟨g,t,u,le,ft,⟨rep,atB.area.upper kept⟩,kb.trans kept,
      ⟨.num ((Interactive.Entry.Conversion.storage v).mp held),fun _ => nofun⟩,x.trans same⟩
  | str str =>
    obtain ⟨slot,limits⟩ := strings str rfl
    obtain ⟨t,u,ft,reg,last,ku,y⟩ := reloadString atB size ptr fit
      (bytesAt.cons.mp data).1 slot.slot (gas+54)
    unfold CPU.returnPC at last
    rw [get_put,ite_eq_left rfl] at last
    have tag : t.get .X15 = 1 := (ft.reg _ (by decide)).trans size
    have kept := kb.trans ku
    refine ⟨gas+54,t,u,by omega,(fr.weaken (by decide)).trans (ft.weaken (by decide)),last,
      kept,⟨.str tag ?_,fun _ _ => ?_⟩,x.trans y⟩
    · rw [reg];exact slot.keep kept
    · rw [reg];exact limits

end Binary
end GWBasic.Proofs.Text.Expression
