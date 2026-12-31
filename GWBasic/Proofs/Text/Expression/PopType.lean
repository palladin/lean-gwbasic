import GWBasic.Proofs.Text.Expression.Pop

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Flow (head)
open Statement (Fragment delimiter)
open Spec (Code Datum)
open Control.Reference (keep)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs : Code} {last : Nat} {a n : Nat} {c : Char} {v : Datum}
  {pending : Spec.Pending} {k : Success} {st : Stack} {b : UInt8} {next : Int64}

namespace Stack

open Interactive.Entry (compared compared_ge compared_eq get_compared)

/-! Inspect a pending operator without taking it off the stack.
A sign defers to the following power. A closing group admits all
binary operators and stops on a delimiter. -/

theorem peek (h : Top w env shadow r loc lines last dst (st.push b) n xs textpc%L.atomReady s m)
    (val : ValueAt st.floor n s m.data v) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last dst (st.push b) n xs textpc%L.atomReady_28 t u ∧
      ValueAt st.floor n t u.data v ∧ t.get .X8 = CPU.widen b ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have room := h.room
  simp only [Stack.room,Stack.push,List.length_append,List.length_singleton] at room
  have ptr : s.get .X6 = .ofNat 64 (64000+st.bytes.length+1) := by
    rw [h.stack.top];simp [Stack.push,Nat.add_assoc]
  obtain ⟨_,byte⟩ := bytesAt.append.mp h.stack.bytes
  obtain ⟨t,run,fr,op⟩ := peekTop ptr (by omega) (by omega) (bytesAt.cons.mp byte).1 0
  obtain ⟨u,last,k,eq⟩ := h.machine.path run gas
  exact ⟨t,u,h.move fr last k,val.keep fr k,op,eq⟩

theorem signPath {c : UInt8} (tag : s.get .X8 = CPU.widen b) (sign : b = 43 ∨ b = 45)
    (ch : s.get .X1 = CPU.widen c) :
    ∃ t, Frame s t [] ∧ Path 5 textpc%L.atomReady_28 s
      (if c = 94 then textpc%L.noPending else textpc%L.popOperator) t := by
  let a := compared s .X8 43
  have ge : a.ge = true := by
    simp only [a,compared_ge,tag]
    rcases sign with rfl|rfl <;> decide
  have p := (Path.step (textstep%L.atomReady_28 s)).add (Path.step (textstep%L.atomReady_32 a))
  rw [ge,ite_eq_right (by decide : (!true) ≠ true)] at p
  let d := compared a .X1 94
  have q := (p.add (Path.step (textstep%L.atomReady_36 a))).add (Path.step (textstep%L.atomReady_40 d))
  have eq : d.equal = true ↔ c = 94 := by
    simp only [d,a,compared_eq,get_compared,ch,beq_iff_eq]
    exact Interactive.Entry.Scan.byte_eq (v := 94)
  by_cases power : c = 94
  · rw [eq.mpr power,ite_eq_right (by decide : (!true) ≠ true)] at q
    rw [ite_eq_left power]
    exact ⟨d,Frame.refl.cmp.cmp,q.add (Path.step (textstep%L.atomReady_44 d))⟩
  · rw [ite_eq_left (by cases e : d.equal with
        | false => rfl
        | true => exact False.elim (power (eq.mp e)))] at q
    rw [ite_eq_right power]
    exact ⟨d,Frame.refl.cmp.cmp,q.extend (by decide)⟩

theorem pendingPath (tag : s.get .X8 = CPU.widen b) (lo : b.toNat < 43) :
    ∃ t, Frame s t [] ∧ Path 6 textpc%L.atomReady_28 s
      (if 31 ≤ b.toNat ∧ b.toNat < 39 then textpc%L.incoming else textpc%L.noPending) t := by
  let a := compared s .X8 43
  have above (x : Word) : x ≤ s.get .X8 ↔ x.toNat ≤ b.toNat := by
    rw [tag,BitVec.le_def];simp [CPU.widen]
  have lt : (!a.ge) = true := by
    simp only [a,compared_ge,Bool.not_eq_true',decide_eq_false_iff_not,above]
    exact Nat.not_le.mpr lo
  have p := (Path.step (textstep%L.atomReady_28 s)).add (Path.step (textstep%L.atomReady_32 a))
  rw [ite_eq_left lt] at p
  let d := compared a .X8 31
  have q := (p.add (Path.step (textstep%L.pendingPriority a))).add (Path.step (textstep%L.pendingPriority_4 d))
  have low : (!d.ge) = true ↔ b.toNat < 31 := by
    simp only [d,a,compared_ge,get_compared,Bool.not_eq_true',decide_eq_false_iff_not,above,Nat.not_le]
    rfl
  by_cases small : b.toNat < 31
  · rw [ite_eq_left (low.mpr small)] at q
    rw [ite_eq_right (by omega : ¬(31 ≤ b.toNat ∧ b.toNat < 39))]
    exact ⟨d,Frame.refl.cmp.cmp,q.extend (by decide)⟩
  rw [ite_eq_right (mt low.mp small)] at q
  let e := compared d .X8 39
  have j := (q.add (Path.step (textstep%L.pendingPriority_8 d))).add
    (Path.step (textstep%L.pendingPriority_12 e))
  have high : (!e.ge) = true ↔ b.toNat < 39 := by
    simp only [e,d,a,compared_ge,get_compared,Bool.not_eq_true',decide_eq_false_iff_not,above,Nat.not_le]
    rfl
  simp only [high] at j
  simp only [and_iff_right (by omega : 31 ≤ b.toNat)]
  exact ⟨e,Frame.refl.cmp.cmp.cmp,j⟩

/-! Follow a completed nested expression through the precedence test
and pop the tag belonging to this level of the evaluator. -/

abbrev regs : List XReg := [.X0,.X5,.X8]

inductive Closes (b : UInt8) (xs : Code) : Prop
  | sign (tag : b = 43 ∨ b = 45) (noPower : head xs ≠ 94)
  | group (tag : b = 40 ∨ b = 2 ∨ b = 4 ∨ b = 8) (done : Incoming.priority (head xs) = 39)

theorem noPending {c : UInt8} (ch : s.get .X1 = CPU.widen c) :
    ∃ t, Frame s t regs ∧ (Incoming.priority c ≠ 39 → t.get .X5 = Incoming.priority c) ∧
      Path 33 textpc%L.noPending s
        (if Incoming.priority c = 39 then textpc%L.popOperator else textpc%L.priority_8) t := by
  let a := s.put .X8 39
  have fa : Frame s a regs := Frame.refl.put (by decide)
  have first : Path 1 textpc%L.noPending s textpc%L.incoming a := Path.step (textstep%Empty.L.noPending s)
  obtain ⟨t,keep,tag,second⟩ := Incoming.decideNext ((fa.reg _ (by decide)).trans ch)
    (show a.get .X8 = 39 by simp [a,get_put])
  have eq : ∀ b : UInt8, Incoming.next b 39 =
      if Incoming.priority b = 39 then textpc%L.popOperator else textpc%L.priority_8 := by decide +kernel
  rw [eq] at second
  exact ⟨t,fa.trans (keep.weaken (by decide)),tag,first.add second⟩

theorem closing (test : Closes b xs) (tag : s.get .X8 = CPU.widen b)
    (ch : s.get .X1 = CPU.widen (head xs)) :
    ∃ t, Frame s t regs ∧ Path 39 textpc%L.atomReady_28 s textpc%L.popOperator t := by
  cases test with
  | sign sign no =>
    obtain ⟨t,fr,path⟩ := signPath tag sign ch
    rw [ite_eq_right no] at path
    exact ⟨t,fr.weaken (by decide),path.extend (by decide)⟩
  | group group done =>
    have facts : b.toNat < 43 ∧ ¬(31 ≤ b.toNat ∧ b.toNat < 39) := by
      rcases group with rfl|rfl|rfl|rfl <;> decide
    obtain ⟨a,fr,path⟩ := pendingPath tag facts.1
    rw [ite_eq_right facts.2] at path
    obtain ⟨t,ft,_,rest⟩ := noPending ((fr.reg _ (by decide)).trans ch)
    rw [ite_eq_left done] at rest
    exact ⟨t,(fr.weaken (by decide)).trans ft,path.add rest⟩

theorem unwind (h : Top w env shadow r loc lines last dst (st.push b) n xs textpc%L.atomReady s m)
    (val : ValueAt st.floor n s m.data v) (test : Closes b xs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs textpc%L.popOperator_28 t u ∧
      ValueAt st.floor n t u.data v ∧ t.get .X8 = CPU.widen b ∧
      Console.cycle .terminal (gas+53) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,d,top,ret,tag,x⟩ := peek h val (gas+7+39)
  obtain ⟨q,fq,path⟩ := closing test tag top.cursor.head
  obtain ⟨k,z,le,atZ,kept,y⟩ := top.machine.walk path (gas+7)
  have nonzero : b ≠ 0 := by
    cases test with
    | sign a _ => rcases a with rfl|rfl <;> decide
    | group a _ => rcases a with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨g,rfl⟩ := splitGas k 7
  obtain ⟨t,u,out,held,op,eq⟩ := pop (top.move fq atZ kept) (ret.keep fq kept) g
  rw [ite_eq_right nonzero] at out
  exact ⟨g,t,u,by omega,out,held,op,(x.trans y).trans eq⟩

/-! The positive sign is an identity for both types. The negative
sign changes only a number. Other tags require a closing parenthesis. -/

verify_text L.popOperator_28 .. L.popOperator_64
verify_text L.numericPop .. L.numericPop_12

def isString : Datum → Bool
  | .num _ => false
  | .str _ => true

theorem typed (val : Returned s d v) : (s.get .X15 == 1) = isString v := by
  cases val with
  | str tag _ => rw [tag];rfl
  | num h =>
    rw [h.width_eq]
    unfold isString
    cases Spec.Value.kind _ <;> rfl

def popPC (b : UInt8) (v : Datum) : Int64 :=
  if b = 43 then textpc%L.atomEnd
  else if b = 45 then if isString v then textpc%L.atomEnd else textpc%L.negate
  else if isString v then textpc%L.popOperator_52 else textpc%L.numericPop_8

theorem popPath (val : Returned s d v) (op : s.get .X8 = CPU.widen b) :
    ∃ t, Frame s t [] ∧ Path 6 textpc%L.popOperator_28 s (popPC b v) t := by
  let a := compared s .X8 43
  have p := (Path.step (textstep%L.popOperator_28 s)).add (Path.step (textstep%L.popOperator_32 a))
  have eq : a.equal = true ↔ b = 43 := by
    simp only [a,compared_eq,op,beq_iff_eq]
    exact Interactive.Entry.Scan.byte_eq (v := 43)
  unfold popPC
  by_cases plus : b = 43
  · rw [ite_eq_left (eq.mpr plus)] at p
    rw [ite_eq_left plus]
    exact ⟨a,Frame.refl.cmp,p.extend (by decide)⟩
  rw [ite_eq_right (mt eq.mp plus)] at p
  rw [ite_eq_right plus]
  let q := compared a .X15 1
  have bits : q.equal = isString v := by rw [←typed val];rfl
  have f := (p.add (Path.step (textstep%L.popOperator_36 a))).add (Path.step (textstep%L.popOperator_40 q))
  let t := compared q .X8 45
  have minus : t.equal = true ↔ b = 45 := by
    simp only [t,q,a,compared_eq,get_compared,op,beq_iff_eq]
    exact Interactive.Entry.Scan.byte_eq (v := 45)
  cases test : isString v with
  | true =>
    rw [bits,test,ite_eq_right (by decide : (!true) ≠ true)] at f
    have path := (f.add (Path.step (textstep%L.popOperator_44 q))).add (Path.step (textstep%L.popOperator_48 t))
    simp only [minus] at path
    exact ⟨t,Frame.refl.cmp.cmp.cmp,path⟩
  | false =>
    rw [bits,test,ite_eq_left (by decide : (!false) = true)] at f
    have path := (f.add (Path.step (textstep%L.numericPop q))).add (Path.step (textstep%L.numericPop_4 t))
    simp only [minus] at path
    exact ⟨t,Frame.refl.cmp.cmp.cmp,path⟩

theorem popped (h : Top w env shadow r loc lines last dst (st.push b) n xs textpc%L.atomReady s m)
    (val : ValueAt st.floor n s m.data v) (test : Closes b xs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs (popPC b v) t u ∧
      ValueAt st.floor n t u.data v ∧ t.get .X8 = CPU.widen b ∧
      Console.cycle .terminal (gas+59) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨i,q,a,hi,before,out,tag,x⟩ := unwind h val test (gas+6)
  obtain ⟨t,ft,path⟩ := popPath out.result tag
  obtain ⟨j,rfl⟩ := splitGas i 6
  obtain ⟨g,u,le,last,kept,y⟩ := before.machine.walk path j
  exact ⟨g,t,u,by omega,before.move ft last kept,out.keep ft kept,
    (ft.reg _ (by decide)).trans tag,x.trans y⟩

end Stack
end GWBasic.Proofs.Text.Expression
