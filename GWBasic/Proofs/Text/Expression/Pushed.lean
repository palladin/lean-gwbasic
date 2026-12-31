import GWBasic.Proofs.Text.Expression.StackMemory
import GWBasic.Proofs.Text.Expression.Skip
import GWBasic.Proofs.Text.Expression.Consume

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put leading get_write byte_widen)
open Kraken.AArch64 (MachineState XReg)
open Interactive.Entry.Flow (packed size)
open Statement (Fragment Cursor)
open Control (Tokens)
open Spec (Code spaces)
open Temps (At Kept Init)
open Control.Reference (keep)
open Control.Path (exec more nextRegs)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs : Code} {last : Nat} {a n : Nat} {c : Char} {k : Success} {st : Stack} {b : UInt8}
  {next : Int64}

namespace Stack

/-! A sign, an opening parenthesis or a conversion width occupies
one byte on the operator stack. The lookahead is refreshed from X4
even when the caller has substituted the width for the '(' byte. -/

section
verify_text L.pushOperator .. L.unaryNext_4

theorem writeOp (top : s.get .X6 = .ofNat 64 n) (fit : n < 65536)
    (val : s.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ t, exec (gas+3) textpc%L.pushOperator s = exec gas textpc%L.unaryNext t ∧
      Frame (s.write (.ofNat 64 n) b) t [.X6,.X27] ∧ t.get .X6 = .ofNat 64 (n+1) := by
  rw [more (textstep%L.pushOperator _),more (textstep%L.pushOperator_4 _),
    more (textstep%L.pushOperator_8 _)]
  simp only [get_put, ite_true, get_write, top, small_mask fit, val, byte_widen, reduceCtorEq, ite_false]
  refine ⟨_, rfl, ?_, ?_⟩
  · have fr : Frame (s.write (.ofNat 64 n) b) ((s.put .X27 (.ofNat 64 n)).write (.ofNat 64 n) b)
        [.X6,.X27] := ⟨rfl, (Frame.refl.put (s := s) (r := .X27) (by decide : XReg.X27 ∈ [XReg.X6,.X27])).reg⟩
    exact fr.put (by decide)
  · rw [get_put, ite_eq_left rfl, BitVec.ofNat_add]; rfl

variable {bs : List UInt8} {tag : UInt8}

theorem advance (h : PointerAt last (tag::packed xs) s) (valid : Tokens xs) (gas : Nat) :
    ∃ t, Frame s t nextRegs ∧ Cursor last (packed (spaces xs)) t ∧
      exec (gas+1+5+leading (packed xs)*5+2) textpc%L.unaryNext s = exec gas textpc%L.unary t := by
  let a := s.put .X30 (textpc%L.unaryNext_4).toUInt64.toBitVec
  let b := a.put .X4 (a.get .X4 + 1)
  have f : Frame s a nextRegs := Frame.refl.put (by decide)
  have fb : Frame s b nextRegs := f.put (by decide)
  have cur : PointerAt last (packed xs) b := by
    have le := h.size
    rw [List.length_cons] at le
    have eq : last - (tag::packed xs).length + 1 = last - (packed xs).length := by
      rw [List.length_cons];omega
    refine ⟨h.fits,by omega,?_,?_⟩
    · rw [←eq];exact (bytesAt.cons.mp h.data).2.same fb.mem
    · unfold b a
      rw [get_put,ite_eq_left rfl,get_put,ite_eq_right (by decide),h.ptr,←eq,BitVec.ofNat_add];rfl
  obtain ⟨t,ft,ptr,run⟩ := cur.skip (gas+1)
  have link : CPU.returnPC b .X30 = textpc%L.unaryNext_4 := by
    simp [CPU.returnPC,b,a,get_put];rfl
  rw [link] at run
  rw [valid.bytes] at ptr
  refine ⟨t,fb.trans (ft.weaken (by decide)),ptr,?_⟩
  rw [more (textstep%L.unaryNext _),more (textstep%Control.Path.L.nextChar _)]
  exact run.trans (more (textstep%L.unaryNext_4 t))

end

/-! Restore the complete direct or stored statement invariant after
the store, the stack increment and the advance to the next token. -/

theorem pushed (h : Top w env shadow r loc lines last dst st n (.char c::xs) pc s m)
    (init : Init s) (op : Frame s t [.X1]) (ready : At n textpc%L.pushOperator t u)
    (upper : CPU.PreservesUpper m.data u.data) (val : t.get .X1 = CPU.widen b)
    (input : Input r (spaces xs)) (used : Consumed (.char c::xs) (spaces xs)) (gas : Nat) :
    ∃ z y, Top w env shadow r loc lines last dst (st.push b) n (spaces xs) textpc%L.unary z y ∧
      Init z ∧ Console.cycle .terminal (gas+11+leading (packed xs)*5) (.running none u) =
        Console.cycle .terminal gas (.running none y) := by
  let i := 64000 + st.bytes.length
  have fit : i < 65536 := by have := limit h.room;unfold i;omega
  obtain ⟨q,run,fr,top⟩ := writeOp ((op.reg _ (by decide)).trans h.stack.top) fit val
    (0+1+5+leading (packed xs)*5+2)
  let w' := s.write (.ofNat 64 i) b
  have fa : Frame w' q [.X1,.X6,.X27] := by
    have first : Frame w' (t.write (.ofNat 64 i) b) [.X1] :=
      ⟨by simp [CPU.State.write,w',op.mem],op.reg⟩
    exact (first.weaken (by decide)).trans (fr.weaken (by decide))
  have update : Preserved s w' :=
    ⟨fun buf hi => buf.write (by omega) fit (.inr (by unfold i;omega)),fun _ _ => rfl⟩
  have cur : Cursor last (c.toNat.toUInt8::packed xs) s := h.cursor
  have ptr : PointerAt last (c.toNat.toUInt8::packed xs) q := by
    refine ⟨cur.fits,cur.size,(update.low cur.data ?_).same fa.mem,(fa.reg _ (by decide)).trans cur.ptr⟩
    have := boundary h
    rw [List.length_append,List.length_singleton]
    have := cur.size;omega
  obtain ⟨z,fz,look,step⟩ := advance ptr h.input.toTail.toTokens.tail 0
  obtain ⟨y,after,kept,eq⟩ := ready.path (run.trans step) gas
  have all : Frame w' z [.X1,.X6,.X27,.X30,.X4] :=
    (fa.weaken (by decide)).trans (fz.weaken (by decide))
  have saved := update.trans (.frame all)
  have k := Kept.upper (n := n) (upper.trans kept)
  have cap := h.capacity
  have shorter := used.shorter
  refine ⟨z,y,⟨h.ok,input,source h.source saved,active h.active saved after k,look,after.area.count,
    by omega,⟨(h.stack.bytes.push fit b).same all.mem,?_,h.stack.floor,?_,h.stack.native.keep k⟩,?_,?_,
      by have := h.depth;change 196608 + 256 + 128 * (args (spaces xs)).length ≤ st.sp;omega,
      h.saved.keep (all.reg .X2 (by decide)) (.kept k) (.scratch saved)⟩,?_,?_⟩
  · rw [fz.reg _ (by decide),top]
    simp [Stack.push,Nat.add_assoc]
  · intro j str mem
    obtain ⟨lt,slot⟩ := h.stack.saved j str mem
    exact ⟨lt,k.string (Nat.lt_of_lt_of_le lt h.stack.floor) slot⟩
  · have := h.room
    unfold room at *
    simp only [Stack.push,List.length_append,List.length_singleton];omega
  · unfold CPU.returnPC;rw [saved.reg _ (by decide)];exact h.link
  · exact ⟨(all.reg _ (by decide)).trans init.sign,(all.reg _ (by decide)).trans init.mantissa,
      (all.reg _ (by decide)).trans init.width,(all.reg _ (by decide)).trans init.exponent⟩
  · rw [show gas+11+leading (packed xs)*5 = gas+(0+1+5+leading (packed xs)*5+2+3) by omega]
    exact eq

end Stack
end GWBasic.Proofs.Text.Expression
