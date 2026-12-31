import GWBasic.Proofs.Text.Expression.Binary.Write

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Flow (packed head size)
open Statement (Fragment Cursor)
open Control (Tokens)
open Spec (Code Token spaces Datum)
open Temps (At Init)
open Control.Reference (keep)

variable {dst : Int64} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs ys : Code} {last : Nat} {a n need : Nat} {c : Char} {v : Datum}
  {pending : Spec.Pending} {k : Success} {b : UInt8}

namespace Binary

open Spec.Expression (Infix)
open Incoming (priority)
open Interactive.Entry.Flow (size_cons)
open Interactive.Entry (Writes compared compared_eq get_compared get_write byte_widen)
open Control.Path (exec nextRegs)
open Control.Path renaming more → silent
open Interactive.Entry.Packed (width clobbered)

variable {op : Infix} {zs tail : Code} {x y : Token} {i : Nat} {left right : Datum}
  {value : Spec.Value}

/-! After writing the width, the machine advances past one or two
operator characters. The last two stores commit the operator and its level. -/

verify_text L.priority_8 .. L.priority_20
verify_text L.pushInfix .. L.pushInfix_44

abbrev tagRegs : List XReg := [.X6,.X15,.X23,.X17,.X14,.X27]

private def putByte (s : CPU.State) (r : XReg) :=
  let addr := mask (s.get .X6)
  ((s.put .X27 addr).write addr (CPU.byte (s.get r))).put .X6 (s.get .X6 + 1)

private theorem store (pos : s.get .X6 = .ofNat 64 n) (fits : n < 65536) (r : XReg) :
    Writes s (putByte s r) n [CPU.byte (s.get r)] [.X6,.X27] ∧
      (putByte s r).get .X6 = .ofNat 64 (n+1) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [putByte,pos,small_mask fits]; rfl
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hq
    simp [putByte,get_put,get_write,Ne.symm hq.1,Ne.symm hq.2]
  · simp [putByte,get_put,pos,BitVec.ofNat_add]

/-- Last part of pushing an operator. X19 addresses the size byte,
X8 is the combined operator and X5 its precedence. -/
theorem pushInfix (pos : s.get .X19 = .ofNat 64 n) (fits : n+3 ≤ 65536)
    (oper : s.get .X8 = CPU.widen (byte op)) (prio : s.get .X5 = CPU.widen (level op)) (gas : Nat) :
    ∃ t, exec (gas+12) textpc%L.pushInfix s = exec gas textpc%L.unary t ∧
      Writes s t (n+1) [byte op,level op] tagRegs ∧
      t.get .X6 = .ofNat 64 (n+3) ∧ Init t := by
  let a := s.put .X6 (s.get .X19 + 1)
  have fr : Frame s a [.X6] := Frame.refl.put (by decide)
  have ptr : a.get .X6 = .ofNat 64 (n+1) := by simp [a,get_put,pos,BitVec.ofNat_add]
  obtain ⟨first,r1⟩ := store ptr (by omega) .X8
  obtain ⟨second,r2⟩ := store r1 (by omega) .X5
  let b := putByte (putByte a .X8) .X5
  let t := (((b.put .X17 0).put .X23 0).put .X15 2).put .X14 0
  have kept : Frame b t [.X17,.X23,.X15,.X14] := by unfold t; keep_registers
  rw [first.reg _ (by decide), fr.reg _ (by decide), prio, byte_widen] at second
  rw [fr.reg _ (by decide), oper, byte_widen] at first
  have wr : Writes a b (n+1) [byte op,level op] [.X6,.X27] := first.join second
  refine ⟨t,?_,((wr.weaken (by decide)).before (fr.weaken (by decide))).after
    (kept.weaken (by decide)),(kept.reg _ (by decide)).trans r2,?_⟩
  · rw [silent (textstep%L.pushInfix _),
    silent (textstep%L.pushInfix_4 _),
    silent (textstep%L.pushInfix_8 _),
    silent (textstep%L.pushInfix_12 _),
    silent (textstep%L.pushInfix_16 _),
    silent (textstep%L.pushInfix_20 _),
    silent (textstep%L.pushInfix_24 _),
    silent (textstep%L.pushInfix_28 _),
    silent (textstep%L.pushInfix_32 _),
    silent (textstep%L.pushInfix_36 _),
    silent (textstep%L.pushInfix_40 _),
    silent (textstep%L.pushInfix_44 _)]
    simp only [t,b,a,putByte,get_put,get_write,ite_true,reduceCtorEq,ite_false]
  · constructor <;> simp [t,get_put]

theorem widthTag {k : UInt8} (pos : s.get .X19 = .ofNat 64 n)
    (fits : n < 65536) (code : CPU.byte (s.get .X15) = k) (gas : Nat) :
    ∃ t, exec (gas+2) textpc%L.priority_16 s = exec gas textpc%L.priority_24 t ∧
      Writes s t n [k] [.X27] := by
  rw [silent (textstep%L.priority_16 _), silent (textstep%L.priority_20 _),
    get_put, ite_eq_left rfl, get_put, ite_eq_right (by decide), pos, small_mask fits,
    code]
  refine ⟨_,rfl,rfl,?_⟩
  intro r hr
  simp only [List.mem_singleton] at hr
  simp [get_put,get_write,Ne.symm hr]

/-! Keep the operator character and pending priority live across the
call to writePacked. The width follows immediately after the payload. -/

abbrev headerRegs : List XReg := .X30 :: clobbered

theorem header (h : At n textpc%L.priority_8 s m) (val : Returned s m.data v)
    (pos : s.get .X6 = .ofNat 64 i) (fit : i + count v + 3 ≤ 65536) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧
      Writes s t i (payload v (s.get .X17) ++ [(count v).toUInt8]) headerRegs ∧
      t.get .X19 = .ofNat 64 (i + count v) ∧ At n textpc%L.priority_24 t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+84) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let a := (s.put .X19 (s.get .X6)).put .X30 textpc%L.priority_16
  have link : Frame s a [.X19,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have path : exec 2 textpc%L.priority_8 s = exec 0 textpc%L.writePacked a := by
    rw [silent (textstep%L.priority_8 _),silent (textstep%L.priority_12 _)]
  obtain ⟨q,atQ,kq,x⟩ := h.path path (gas+82)
  obtain ⟨j,b,p,lo,wr,ptr,atP,kp,y⟩ := write atQ (val.keep link kq) (i := i)
    (by simp [a,get_put,pos]) (by omega) (by simp [CPU.returnPC,a,get_put];rfl) (gas+2)
  rw [link.reg _ (by decide)] at wr
  have prior : Writes s b i (payload v (s.get .X17)) headerRegs :=
    (wr.weaken (by decide)).before (link.weaken (by decide))
  obtain ⟨g,rfl⟩ := splitGas j 2
  obtain ⟨t,run,app⟩ := widthTag ptr (by omega)
    (show CPU.byte (b.get .X15) = (count v).toUInt8 by rw [prior.reg _ (by decide),width_byte val]) 0
  obtain ⟨u,last,ku,z⟩ := atP.path run g
  refine ⟨g,t,u,by omega,?_,(app.reg _ (by decide)).trans ptr,last,
    kq.trans (kp.trans ku),(x.trans y).trans z⟩
  apply prior.join
  rw [(sizes v (s.get .X17)).1]
  exact app.weaken (by decide)

/-! The machine combines two signs only at comparison priority.
The range check is an unsigned subtraction modulo the register width. -/

section
open Interactive.Entry (compared_ge)

verify_text L.priority_24 .. L.priority_64

def combinePC (op : Infix) (first second : UInt8) : Int64 :=
  if level op = 36 ∧ (second = 60 ∨ second = 61 ∨ second = 62) ∧ second ≠ first then
    textpc%L.priority_60 else textpc%L.pushInfix

theorem combine {first : UInt8} (left : s.get .X8 = CPU.widen first)
    (right : s.get .X1 = CPU.widen b) (prio : s.get .X5 = CPU.widen (level op)) :
    ∃ t, Frame s t [.X0] ∧ Path 7 textpc%L.priority_32 s (combinePC op first b) t := by
  let c := compared s .X5 36
  have p := (Path.step (textstep%L.priority_32 s)).add (Path.step (textstep%L.priority_36 c))
  have eq : (!c.equal) = true ↔ level op ≠ 36 := by
    simp only [c,compared_eq,prio,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (Interactive.Entry.Scan.byte_eq (v := 36))
  unfold combinePC
  by_cases rel : level op = 36
  case neg =>
    rw [ite_eq_left (eq.mpr rel)] at p
    rw [ite_eq_right (fun k => rel k.1)]
    exact ⟨c,Frame.refl.cmp,p.extend (by decide)⟩
  rw [ite_eq_right (mt eq.mp (not_not_intro rel))] at p
  let d := c.put .X0 (c.get .X1 - 60)
  let e := compared d .X0 3
  have q := ((p.add (Path.step (textstep%L.priority_40 c))).add (Path.step (textstep%L.priority_44 d))).add
    (Path.step (textstep%L.priority_48 e))
  have test : e.ge = true ↔ ¬ (b = 60 ∨ b = 61 ∨ b = 62) := by
    simp only [e,d,c,compared_ge,get_compared,get_put,ite_true,right]
    exact (by decide +kernel : ∀ b : UInt8, decide (3 ≤ CPU.widen b - 60) = true ↔
      ¬ (b = 60 ∨ b = 61 ∨ b = 62)) b
  have fe : Frame s e [.X0] := (Frame.refl.cmp.put (by decide)).cmp
  by_cases follows : b = 60 ∨ b = 61 ∨ b = 62
  case neg =>
    rw [ite_eq_left (test.mpr follows)] at q
    rw [ite_eq_right (fun k => follows k.2.1)]
    exact ⟨e,fe,q.extend (by decide)⟩
  rw [ite_eq_right (mt test.mp (not_not_intro follows))] at q
  let t := compared e .X1 (e.get .X8 <<< 0)
  have last := (q.add (Path.step (textstep%L.priority_52 e))).add (Path.step (textstep%L.priority_56 t))
  have same : t.equal = true ↔ b = first := by
    simp only [t,compared_eq,BitVec.shiftLeft_zero,fe.reg _ (by decide : XReg.X1 ∉ [XReg.X0]),
      fe.reg _ (by decide : XReg.X8 ∉ [XReg.X0]),right,left,beq_iff_eq]
    exact Interactive.Entry.Scan.byte_eq
  simp only [same] at last
  simp only [rel,follows,true_and,ne_eq,ite_not]
  exact ⟨t,fe.cmp,last⟩

end

/-! Read an optional second comparison sign. Only the consumed
prefix pays for whitespace skipped by nextChar. -/

abbrev readRegs : List XReg := [.X8,.X0] ++ nextRegs

theorem followingSign (h : At n textpc%L.priority_32 s m) (valid : Tokens xs)
    (cur : Cursor last (packed xs) s) (left : s.get .X8 = CPU.widen b)
    (prio : s.get .X5 = CPU.widen (level op)) (sign : Second op b xs ys)
    (lo : need + 5 * size xs + 15 ≤ gas) :
    ∃ g t u, need + 5 * size ys ≤ g ∧ At n textpc%L.pushInfix t u ∧
      Frame s t readRegs ∧ t.get .X8 = CPU.widen (byte op) ∧ Cursor last (packed ys) t ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨k,rfl⟩ := splitGas gas 7
  obtain ⟨q,fr,path⟩ := combine (b := head xs) left cur.head prio
  obtain ⟨g,a,le,before,ka,x⟩ := h.walk path k
  unfold combinePC at before
  cases sign with
  | one single value =>
    unfold joins at single
    rw [ite_eq_right single] at before
    exact ⟨g,q,a,by omega,before,fr.weaken (by decide),(fr.reg _ (by decide)).trans (left.trans value),
      keep cur fr,ka,x⟩
  | @two c zs pair value =>
    have joined : joins op b (head (.char c::zs)) := pair
    unfold joins at joined
    rw [ite_eq_left joined] at before
    have pay : need + 5 * size (spaces zs) + Temps.skipCost zs + 1 ≤ g := by
      have := valid.tail.length
      rw [size_cons] at lo
      unfold Temps.skipCost;omega
    obtain ⟨j,rfl⟩ := splitGas g (Temps.skipCost zs + 1)
    let v := q.put .X8 (q.get .X8 + q.get .X1)
    have fv : Frame s v [.X8,.X0] := (fr.weaken (by decide)).put (by decide)
    have cv : Cursor last (c.toNat.toUInt8::packed zs) v := keep cur fv
    obtain ⟨p,atP,kp,y⟩ := before.step (textstep%L.priority_60 q) (j+Temps.skipCost zs)
    rw [BitVec.shiftLeft_zero] at atP
    have start : At n textpc%L.priority_64 v p := atP
    obtain ⟨t,u,ft,last,kt,ku,z⟩ := start.next (dst := textpc%L.pushInfix) valid.tail cv
      (textstep%L.priority_64 _) j
    rw [←Nat.add_assoc] at x
    refine ⟨j,t,u,by omega,last,(fv.weaken (by decide)).trans (ft.weaken (by decide)),?_,kt,
      ka.trans (kp.trans ku),(x.trans y).trans z⟩
    rw [ft.reg _ (by decide)]
    simp only [v,get_put,ite_true,fr.reg .X8 (by decide),fr.reg .X1 (by decide),left,cur.head]
    exact value

end Binary
end GWBasic.Proofs.Text.Expression
