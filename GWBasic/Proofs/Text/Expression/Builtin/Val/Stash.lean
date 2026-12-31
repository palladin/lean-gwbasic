import GWBasic.Proofs.Text.Expression.Builtin.Val.Buffer
import GWBasic.Proofs.Text.Expression.Calls.Store
import GWBasic.Proofs.Text.Expression.Calls.Write
import GWBasic.Proofs.Text.Expression.Calls.Recover

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment)
open Spec (Code Datum)
open Temps (At Kept)
open Control.Reference (keep)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs : Code} {last : Nat} {a n : Nat} {v : Datum} {k : Success} {st : Stack}
  {b : UInt8}

namespace Builtin

open Calls (Space Slot)

variable {next : Int64} {rs : List XReg} {f : Fn} {c : Context st dst f} {target : Int64}
  {x : String} {i : Word}

namespace Val

/-! Copy a complete VAL argument from its string slot and read its first nonblank byte. -/

verify_text L.parseValue .. L.parseValue

theorem copy (h : Top w env shadow r loc lines last target st n xs textpc%L.parseValue_12 s m)
    (slot : StringAt m.data i x) (ptr : s.get .X17 = address i) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Memory s t ∧ At n textpc%L.valueStart_12 t u ∧
      InputAt t 0 ((Variables.chars x).filter takeByte) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3068) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let q := s.put .X8 (CPU.widen x.length.toUInt8)
  let y := q.put .X2 0
  let z := y.put .X3 0
  have fr : Frame s z [.X8,.X2,.X3] := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  obtain ⟨a,ha,ka,ea⟩ := lengthByte h slot ptr .X8 (gas+3067)
  obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.parseValue_16 q) (gas+3066)
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.parseValue_20 y) (gas+3065)
  have old := ka.trans (kb.trans kd)
  have init : Span z d.data i x 0 [] := by
    refine ⟨slot.keep old,Nat.zero_le _,Nat.le_refl _,(fr.reg _ (by decide)).trans ptr,?_,?_,?_,bytesAt.nil⟩
    all_goals simp [q,y,z,get_put,widen _ slot.short]
  let base := gas+3063-12*x.length
  have small := slot.short
  obtain ⟨l,p,v,le,mem,hv,end',kv,ev⟩ := loop hd init base
  rw [show base+12*(x.length-0)+2 = gas+3065 by unfold base;omega] at ev
  obtain ⟨j,rfl⟩ := splitGas l 3
  obtain ⟨t,u,mem',last',buf,ku,eu⟩ := start hv end' j
  simp only [List.drop_zero,List.nil_append] at buf
  exact ⟨j,t,u,by unfold base at le;omega,(Memory.frame fr).trans (mem.trans mem'),
    last',buf,old.trans (kv.trans ku),ea.trans (eb.trans (ed.trans (ev.trans eu)))⟩

/-! Protect the current lookahead byte, expression cursor and BASIC line number in the function frame. -/

section
variable {e : MachineData} {j p : Nat} {v : Spec.Value}

structure Saved (d : MachineData) (p : Nat) (s : CPU.State) : Prop where
  look : Slot d (p+40) (s.get .X1)
  cursor : Slot d (p+48) (s.get .X4)
  line : Slot d (p+56) (s.get .X12)

theorem Saved.keep (h : Saved d p s) (k : CPU.PreservesUpper d e)
    (lo : 196608 ≤ p) (hi : p+80 ≤ 262144) : Saved e p s :=
  ⟨h.look.keep (by omega) k,h.cursor.keep (by omega) k,h.line.keep (by omega) k⟩

theorem outside (c : Context st dst f) (j : Nat) (v : Word) (mem : (j,v) ∈ c.stack.slots) :
    j+8 ≤ c.p+40 ∨ c.p+80 ≤ j := by
  rcases List.mem_append.mp mem with localSlot|older
  · simp only [Context.slots,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at localSlot
    omega
  · exact .inr (c.offset ▸ c.older _ _ older)

theorem save (h : Top w env shadow r loc lines last target c.stack n xs textpc%L.parseValue_4 s m)
    (gas : Nat) :
    ∃ u, Top w env shadow r loc lines last target c.stack n xs textpc%L.parseValue_12 s u ∧
      Calls.Preserved st.sp m.data u.data ∧ Saved u.data c.p s ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have sp : Space m.data c.p := Space.live h
  have off := c.offset
  have hi := c.upper
  obtain ⟨a,ha,sa,ka,one,four,first,ea⟩ := Calls.store h.machine sp .X1 .X4 40
    (by omega : c.p+40+16 ≤ st.sp) hi (gas+1)
  obtain ⟨u,last',su,ku,line,second,eu⟩ := Calls.saveWord ha sa (.reg .X12) 56
    (by omega : c.p+56+8 ≤ st.sp) hi gas
  have k := ka.trans ku
  refine ⟨u,⟨h.ok,h.input,h.source,k.active h.active (Frame.refl (rs:=[])) last' su,h.cursor,
    last'.area.count,h.capacity,⟨h.stack.bytes,h.stack.top,h.stack.floor,?_,
    ⟨su.lower,su.upper,su.aligned,?_⟩⟩,h.room,h.link,h.depth,h.saved.keep rfl k.fields (.same rfl)⟩,k,
    ⟨second _ _ (by omega) (.inl (by omega)) one,second _ _ (by omega) (.inl (by omega)) four,line⟩,
    ea.trans eu⟩
  · intro j text mem
    obtain ⟨le,str⟩ := h.stack.saved j text mem
    exact ⟨le,k.string str⟩
  · intro j v mem
    have := outside c j v mem
    obtain ⟨lo,up,old⟩ := h.stack.native.saved _ _ mem
    exact ⟨lo,up,second _ _ up (by omega) (first _ _ up (by omega) old)⟩

end

/-! The final sign word is disjoint from the saved caller registers and from all older function frames. -/

variable {e : MachineData} {j p : Nat} {neg : Bool} {v : Spec.Value}

structure Stash {st : Stack} {dst : Int64} {f : Fn} (c : Context st dst f)
    (s : CPU.State) (d e : MachineData) : Prop where
  sp : Space e c.p
  saved : Saved e c.p s
  frames : Stack.Native c.p c.stack.slots e
  kept : Calls.Preserved st.sp d e

variable {after : MachineData}

theorem Stash.keep (h : Stash c s d e) (k : CPU.PreservesUpper e after) :
    Stash c s d after :=
  ⟨h.sp.keep k,h.saved.keep k h.sp.lower (by have := c.offset;have := c.upper;omega),
    h.frames.keep (Temps.Kept.upper (n:=0) k),h.kept.trans (.upper k)⟩

theorem storeSign (h : At n pc t m) (old : Stash c s d m.data)
    (reg : Kraken.AArch64.XRegOrXzr) (gas : Nat)
    (op : ImageIndex.opcode pc = Calls.str reg 64 := by rfl)
    (code : index pc < ImageIndex.codeSize := by decide +kernel)
    (next : addressOK ImageIndex.codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) t u ∧ Stash c s d u.data ∧ Slot u.data (c.p+64) (Calls.value t reg) ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have off := c.offset
  have hi := c.upper
  obtain ⟨u,last',sp,ku,word,prev,eq⟩ := Calls.saveWord h old.sp reg 64
    (by omega : c.p+64+8 ≤ st.sp) hi gas op code next
  refine ⟨u,last',⟨sp,⟨prev _ _ (by omega) (.inl (by omega)) old.saved.look,
    prev _ _ (by omega) (.inl (by omega)) old.saved.cursor,
    prev _ _ (by omega) (.inl (by omega)) old.saved.line⟩,
    ⟨sp.lower,sp.upper,sp.aligned,?_⟩,old.kept.trans ku⟩,word,eq⟩
  intro j v mem
  obtain ⟨lo,up,read⟩ := old.frames.saved _ _ mem
  have := outside c j v mem
  exact ⟨lo,up,prev _ _ up (by omega) read⟩

def minusWord (neg : Bool) : Word := if neg then 45 else 0

structure Signed {st : Stack} {dst : Int64} {f : Fn} (c : Context st dst f)
    (s : CPU.State) (d e : MachineData) (neg : Bool) : Prop extends Stash c s d e where
  sign : Slot e (c.p+64) (minusWord neg)

theorem Signed.keep (h : Signed c s d e neg) (k : CPU.PreservesUpper e after) :
    Signed c s d after neg := by
  have := c.offset
  have := c.upper
  have := h.sp.lower
  exact ⟨h.toStash.keep k,h.sign.keep (by omega) k⟩

end Val
end Builtin
end GWBasic.Proofs.Text.Expression
