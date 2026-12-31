import GWBasic.Proofs.Text.Print.Using.Pattern

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame compared compared_eq)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)
open Spec.Text (Field)
open Entry.Flow (size)
open Spec (Code)
open Spec.Session (perform lift)

variable {m u : MachineState} {s t : CPU.State} {n k : Nat} {pc dst : Int64} {b : UInt8}
  {rs : List XReg} {cs ds : List Char} {c : Char} {d e : MachineData} {z : Nat} {a : CPU.State}
  {w : Spec.Workspace} {loc : Option Nat} {tail : Code} {mask : String} {ls : List Char}

/-! Split the mask into a literal prefix, a run of hashes, an optional decimal part and the remaining literal characters. -/

def literal (cs : List Char) := cs.takeWhile (· != '#')
def atField (cs : List Char) := cs.drop (literal cs).length
def hashes (cs : List Char) := (cs.takeWhile (· == '#')).length
def afterWhole (cs : List Char) := cs.drop (hashes cs)
def decimals (ds : List Char) := if ds.head? == some '.' then 1 + hashes ds.tail else 0
def fieldWidth (cs : List Char) := hashes cs + decimals (afterWhole cs)
def afterField (cs : List Char) := (afterWhole cs).drop (decimals (afterWhole cs))

def formatOf (ls : List Char) : Field :=
  let cs := atField ls
  ⟨String.ofList (literal ls),decimals (afterWhole cs) - 1,fieldWidth cs,String.ofList (afterField cs)⟩

theorem hashCount (c : Char) (cs : List Char) :
    hashes (c::cs) = if c = '#' then hashes cs + 1 else 0 := by
  simp only [hashes,List.takeWhile_cons,beq_iff_eq]
  split <;> rfl

theorem nextHash (cs : List Char) : afterWhole ('#'::cs) = afterWhole cs := by
  simp [afterWhole,hashCount]

theorem literalStep (c : Char) (cs : List Char) :
    literal (c::cs) = if c = '#' then [] else c :: literal cs := by
  by_cases eq : c = '#' <;> simp [eq,literal]

theorem found (cs : List Char) : atField cs = [] ∨ ∃ ds, atField cs = '#'::ds := by
  induction cs with
  | nil => exact .inl rfl
  | cons c cs ih =>
    by_cases h : c = '#'
    · subst c;exact .inr ⟨cs,rfl⟩
    simpa [atField,literalStep,h] using ih

theorem fieldBound (cs : List Char) : fieldWidth cs ≤ cs.length := by
  have bound : hashes cs ≤ cs.length := (List.takeWhile_prefix _).length_le
  have extra : ∀ ds, decimals ds ≤ ds.length := by
    intro ds
    cases ds with
    | nil => exact Nat.le_refl _
    | cons c ds =>
      have : hashes ds ≤ ds.length := (List.takeWhile_prefix _).length_le
      simp only [decimals,List.tail_cons,List.length_cons]
      split <;> omega
  have := extra (afterWhole cs)
  rw [afterWhole,List.length_drop] at this
  unfold fieldWidth afterWhole
  omega

def pattern (key : Word) (mask : String) (ok : fieldWidth (atField mask.toList) ≤ 24) : Pattern := by
  let ls := mask.toList
  let cs := atField ls
  refine ⟨key,mask,formatOf ls,(literal ls).length + fieldWidth cs,?_,?_,?_,?_,ok⟩
  · have eq : literal ls ++ ls.dropWhile (· != '#') = ls := List.takeWhile_append_dropWhile
    simp only [formatOf,String.toList_ofList,String.length_ofList]
    change literal ls = ls.take (literal ls).length
    conv => rhs; arg 2; rw [←eq]
    rw [List.take_left]
  · simp only [formatOf,String.toList_ofList,afterField,afterWhole,atField,fieldWidth,cs,ls,
      List.drop_drop,Nat.add_assoc]
  · have : (literal ls).length ≤ ls.length := (List.takeWhile_prefix _).length_le
    simp only [formatOf,String.length_ofList,afterField,afterWhole,atField,List.length_drop]
    rw [←String.length_toList];change _ ≤ ls.length
    omega
  · simp only [formatOf,ls]
    unfold fieldWidth at ok
    omega

theorem parseMask {s : Spec.State} {e : Spec.Environment} {k : Action.Done Field} :
    perform .terminal s loc e (Spec.Text.field mask) k =
      if atField mask.toList = [] then lift e (Spec.report .terminal s loc .illegal)
      else if fieldWidth (atField mask.toList) ≤ 24 then k e s (formatOf mask.toList)
      else lift e (Spec.report .terminal s loc .illegal) := by
  let cs := atField mask.toList
  have eq : Spec.Text.field mask = (do
      Spec.Action.expect (hashes cs != 0) .illegal
      Spec.Action.expect (fieldWidth cs ≤ 24) .illegal
      return formatOf mask.toList) := rfl
  rw [eq]
  rcases found mask.toList with missed | ⟨ds,hit⟩
  · rw [ite_eq_left missed,show hashes cs = 0 by unfold cs;rw [missed];rfl]
    rfl
  have has : (hashes cs != 0) = true := by simp [cs,hit,hashCount]
  rw [has,ite_eq_right (by rw [hit];simp)]
  by_cases ok : fieldWidth cs ≤ 24
  · rw [decide_eq_true ok,ite_eq_left ok]
    rfl
  rw [decide_eq_false ok,ite_eq_right ok]
  rfl

/-! The mask cursor points at an unread byte string and X3 is its one-past-the-end address. -/

verify_text L.usingCommand_8 .. L.usingCommand_8
verify_text L.usingCommand_16 .. L.usingCommand_24
verify_text L.usingCommand_32 .. L.usingCommand_32
verify_text L.usingCommand_40 .. L.maskPrefix_4
verify_text L.maskPrefix_12 .. L.fieldStartMask
verify_text L.fieldStartMask_8 .. L.fieldHashes_8
verify_text L.fieldHashes_16 .. L.fractionalHashes_8
verify_text L.fractionalHashes_16 .. L.maskEnd
verify_text L.maskEnd_8 .. L.maskEnd_16
verify_text L.maskEnd_24 .. L.maskEnd_24

structure Window (s : CPU.State) (d : MachineData) (cs : List Char) : Prop where
  buf : Buffer d (s.get .X5) cs
  limit : s.get .X3 = s.get .X5 + .ofNat 64 cs.length
  short : cs.length < 256

theorem Window.keep (h : Window s m.data cs) (a : At n pc s m) (b : At n dst t u)
    (fr : Frame s t rs) (upper : CPU.PreservesUpper m.data u.data)
    (ptr : XReg.X5 ∉ rs := by decide) (last : XReg.X3 ∉ rs := by decide) : Window t u.data cs := by
  refine ⟨?_,by rw [fr.reg _ last,fr.reg _ ptr,h.limit],h.short⟩
  rw [fr.reg _ ptr]
  exact h.buf.keep (a.rep.state.data.pc s.pc) (b.rep.state.data.pc t.pc) fr.mem upper

theorem Window.advance (h : Window s m.data (c::cs)) (a : At n pc s m) (b : At n dst t u)
    (fr : Frame s t rs) (upper : CPU.PreservesUpper m.data u.data)
    (ptr : t.get .X5 = s.get .X5 + 1) (last : XReg.X3 ∉ rs := by decide) : Window t u.data cs := by
  have := h.short
  rw [List.length_cons] at this
  refine ⟨?_,?_,by omega⟩
  · rw [ptr]
    exact h.buf.tail.keep (a.rep.state.data.pc s.pc) (b.rep.state.data.pc t.pc) fr.mem upper
  rw [fr.reg _ last,ptr,h.limit,List.length_cons,BitVec.ofNat_add,BitVec.add_assoc,
    BitVec.add_comm (.ofNat 64 cs.length)]
  rfl

theorem Window.test (h : Window s d cs) :
    (compared s .X5 (s.get .X3)).equal = true ↔ cs = [] := by
  rw [compared_eq,beq_iff_eq,h.limit]
  constructor
  · intro eq
    have size := h.short
    rw [BitVec.add_comm] at eq
    have z := congrArg (fun w : Word => (w-s.get .X5).toNat) eq
    simp only [BitVec.sub_self,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at z
    change 0 = cs.length % 2^64 at z
    exact List.length_eq_zero_iff.mp (by omega)
  rintro rfl
  simp

theorem byteEq (small : c.toNat ≤ 255) :
    CPU.widen c.toNat.toUInt8 = CPU.widen b ↔ c = Char.ofNat b.toNat := by
  rw [Entry.Scan.byte_eq,←UInt8.toNat_inj]
  have eq : c.toNat.toUInt8.toNat = c.toNat := Nat.mod_eq_of_lt (by omega : c.toNat < 256)
  rw [eq]
  constructor
  · intro h;rw [←h,Char.ofNat_toNat]
  intro h;rw [h]
  exact (show ∀ x : UInt8, (Char.ofNat x.toNat).toNat = x.toNat by decide +kernel) b

end GWBasic.Proofs.Text.Print.Using
