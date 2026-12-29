import GWBasic.Proofs.Interactive.Expression.Peek
import GWBasic.Proofs.Interactive.Assignment.Write
import GWBasic.Proofs.Interactive.Addition.Operands
import GWBasic.Proofs.Interactive.Store.Region

/-! A pending binary operator saves its left operand in the same packed format as a variable. Width, operator and its priority follow it. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces Op)
open Spec.Parser (operand expression primary rejectAfter)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg} {st : Stack}
  {op : Op}

def byte : Op → UInt8
  | .plus => 43
  | .minus => 45
  | .times => 42
  | .divide => 47
  | .quotient => 92
  | .modulo => 243
  | .test .lt => 60
  | .test .eq => 61
  | .test .gt => 62
  | .test .le => 121
  | .test .ge => 123
  | .test .ne => 122

def opWord (op : Op) := CPU.widen (byte op)

/-- The priority byte stored by the quotation is 32 plus the
index of the tighter operand level in the Lean parser. -/
def rank : Op → Nat
  | .times | .divide => 0
  | .quotient => 1
  | .modulo => 2
  | .plus | .minus => 3
  | .test _ => 4

def priority (op : Op) := (32 + rank op).toUInt8

def payload (v : Value) := valueBytes (storageValue v)
def pending (v : Value) (op : Op) := payload v ++ [(bytes v.kind).toUInt8, byte op, priority op]
def Stack.save (st : Stack) (v : Value) (op : Op) :=
  {st with ops := st.ops ++ pending v op}

theorem payload_length (v : Value) : (payload v).length = bytes v.kind := by
  rw [payload,Packed.size,storageValue_kind]

theorem pending_length (v : Value) (op : Op) :
    (pending v op).length = bytes v.kind + 3 := by simp [pending,payload_length]

verify_pc L.priority_8 .. L.pushInfix_44

abbrev tagRegs : List XReg := [.X6,.X15,.X23,.X17,.X14,.X27]

abbrev savedRegs : List XReg := [.X6,.X15,.X23,.X30,.X8,.X1,.X4] ++ clobbered

private def putByte (m : CPU.State) (r : XReg) :=
  let addr := mask (m.get .X6)
  ((m.put .X27 addr).write addr (CPU.byte (m.get r))).put .X6 (m.get .X6 + 1)

private theorem store (pos : m.get .X6 = .ofNat 64 n) (fits : n < 65536) (r : XReg) :
    Writes m (putByte m r) n [CPU.byte (m.get r)] [.X6,.X27] ∧
      (putByte m r).get .X6 = .ofNat 64 (n+1) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [putByte,pos,small_mask fits]; rfl
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hq
    simp [putByte,get_put,get_write,Ne.symm hq.1,Ne.symm hq.2]
  · simp [putByte,get_put,pos,BitVec.ofNat_add]

/-- Last part of pushing an operator. X19 addresses the size byte,
X8 is the combined operator and X5 its precedence. -/
theorem pushInfix (pos : m.get .X19 = .ofNat 64 n) (fits : n+3 ≤ 65536)
    (oper : m.get .X8 = opWord op) (prio : m.get .X5 = CPU.widen (priority op)) (gas : Nat) :
    ∃ t, exec (gas+12) pc%L.pushInfix m = exec gas pc%L.unary t ∧
      Writes m t (n+1) [byte op,priority op] tagRegs ∧
      t.get .X6 = .ofNat 64 (n+3) ∧ Init t := by
  let a := m.put .X6 (m.get .X19 + 1)
  have fr : Frame m a [.X6] := Frame.refl.put (by decide)
  have ptr : a.get .X6 = .ofNat 64 (n+1) := by simp [a,get_put,pos,BitVec.ofNat_add]
  obtain ⟨first,r1⟩ := store ptr (by omega) .X8
  obtain ⟨second,r2⟩ := store r1 (by omega) .X5
  let b := putByte (putByte a .X8) .X5
  let t := (((b.put .X17 0).put .X23 0).put .X15 2).put .X14 0
  have kept : Frame b t [.X17,.X23,.X15,.X14] := by unfold t; keep_registers
  rw [first.reg _ (by decide), fr.reg _ (by decide), prio, byte_widen] at second
  rw [fr.reg _ (by decide), oper, opWord, byte_widen] at first
  have wr : Writes a b (n+1) [byte op,priority op] [.X6,.X27] := first.join second
  refine ⟨t,?_,((wr.weaken (by decide)).before (fr.weaken (by decide))).after
    (kept.weaken (by decide)),(kept.reg _ (by decide)).trans r2,?_⟩
  · execute_pc L.pushInfix .. L.pushInfix_44
    simp only [t,b,a,putByte,get_put,get_write,ite_true,reduceCtorEq,ite_false]
  · constructor <;> simp [t,get_put]

private theorem widthTag {k : NumericType} (pos : m.get .X19 = .ofNat 64 n)
    (fits : n < 65536) (code : m.get .X15 = width k) (gas : Nat) :
    ∃ t, exec (gas+2) pc%L.priority_16 m = exec gas pc%L.priority_24 t ∧
      Writes m t n [(bytes k).toUInt8] [.X27] := by
  rw [more (step%L.priority_16 _), more (step%L.priority_20 _),
    get_put, ite_eq_left rfl, get_put, ite_eq_right (by decide), pos, small_mask fits,
    show CPU.byte (m.get .X15) = (bytes k).toUInt8 by rw [code]; cases k <;> rfl]
  refine ⟨_,rfl,rfl,?_⟩
  intro r hr
  simp only [List.mem_singleton] at hr
  simp [get_put,get_write,Ne.symm hr]

theorem writeFrame (val : Holds m v) (pos : m.get .X6 = .ofNat 64 n)
    (fits : n+bytes v.kind+3 ≤ 65536) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+84) pc%L.priority_8 m = exec g pc%L.priority_24 t ∧
      Writes m t n (payload v ++ [(bytes v.kind).toUInt8]) (.X30 :: clobbered) ∧
      t.get .X19 = .ofNat 64 (n+bytes v.kind) := by
  let a := (m.put .X19 (m.get .X6)).put .X30 pc%L.priority_16
  have link : Frame m a [.X19,.X30] := (Frame.refl.put (by decide)).put (by decide)
  obtain ⟨g,b,fuel,wr,endPtr,run⟩ := writeValue (val.frame link) (a := n)
    (by simp [a,get_put,pos]) (by omega) (gas+2)
  rw [show CPU.returnPC a .X30 = pc%L.priority_16 by simp [CPU.returnPC,a,get_put]; rfl] at run
  obtain ⟨j,rfl⟩ := splitGas g 2
  have prior : Writes m b n (payload v) (.X30 :: clobbered) :=
    (wr.weaken (by decide)).before (link.weaken (by decide))
  obtain ⟨t,go,app⟩ := widthTag endPtr (by omega) ((prior.reg _ (by decide)).trans val.width_eq) j
  execute_pc L.priority_8 .. L.priority_12
  change ∃ g t, gas ≤ g ∧ exec (gas+82) pc%L.writePacked a = exec g pc%L.priority_24 t ∧ _
  rw [run,go]
  refine ⟨j,t,by omega,rfl,?_,(app.reg _ (by decide)).trans endPtr⟩
  apply prior.join
  rw [payload_length]
  exact app.weaken (by decide)

theorem statusFill {bs : List UInt8} (h : Status s p stop m)
    (lo : 64000 ≤ n) (hi : n+bs.length ≤ 65536) :
    Status s p stop {m with mem := fill m.mem n bs} := by
  induction bs generalizing m n with
  | nil => exact h
  | cons b bs ih =>
    rw [List.length_cons] at hi
    have a := h.active
    have next : Status s p stop (m.write (.ofNat 64 n) b) :=
      ⟨⟨a.valid,a.stored.scratch (by omega) (.inr (by omega)) b,a.limit,a.width,a.column,
        a.direct,a.frames.scratch (by omega) (by omega) b,a.location⟩,h.place.keep rfl rfl,h.source⟩
    exact ih (n := n+1) next (by omega) (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
