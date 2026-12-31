import GWBasic.Proofs.Text.Expression.Binary.Order
import GWBasic.Proofs.Text.Expression.Binary.Restore
import GWBasic.Proofs.Text.Expression.Binary.Push

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame splitGas)
open Kraken.AArch64 (MachineState)
open Interactive.Entry.Flow (packed head)
open Statement (Fragment)
open Spec (Code Token spaces Datum)
open Spec.Session (perform)
open Control.Reference (keep)
open Spec.Expression (parse)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs ys : Code} {P : Invariant} {last : Nat} {a n : Nat} {c : Char} {v : Datum} {fuel : Nat}
  {pending : Spec.Pending} {k : Success} {st : Stack} {b : UInt8} {prec : Nat}

namespace Binary

open Spec.Expression (Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)

variable {op : Infix} {zs tail : Code} {x y : Token}

/-! Trace the lookahead through the priority comparison. The push
starts at priority_8 with the selected level in X5. -/

section
open Stack (regs)

variable {ch top : UInt8}

def ShiftPath (op : Infix) (s : CPU.State) :=
  ∃ t, Frame s t regs ∧ t.get .X5 = CPU.widen (level op) ∧
    Path 39 textpc%L.atomReady_28 s textpc%L.priority_8 t

theorem shiftDefault (eq : priority ch = CPU.widen (level op)) (ht : s.get .X1 = CPU.widen ch)
    (start : Path 6 textpc%L.atomReady_28 s textpc%L.noPending t) (fr : Frame s t []) :
    ShiftPath op s := by
  obtain ⟨q,fq,tag,run⟩ := Stack.noPending ((fr.reg _ (by decide)).trans ht)
  rw [ite_eq_right (present eq)] at run
  exact ⟨q,(fr.weaken (by decide)).trans fq,(tag (present eq)).trans eq,start.add run⟩

theorem shiftSign (eq : priority ch = CPU.widen (level op)) (ht : s.get .X1 = CPU.widen ch)
    (tag : s.get .X8 = CPU.widen top) (sign : top = 43 ∨ top = 45) (le : 8 ≤ rank op) :
    ShiftPath op s := by
  obtain ⟨q,fr,run⟩ := Stack.signPath tag sign ht
  rw [ite_eq_left (above eq le)] at run
  exact shiftDefault eq ht (run.extend (by decide)) fr

theorem shiftGroup (eq : priority ch = CPU.widen (level op)) (ht : s.get .X1 = CPU.widen ch)
    (tag : s.get .X8 = CPU.widen top) (sign : Stack.group top) : ShiftPath op s := by
  have facts : top.toNat < 43 ∧ ¬(31 ≤ top.toNat ∧ top.toNat < 39) := by
    rcases sign with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨q,fr,run⟩ := Stack.pendingPath tag facts.1
  rw [ite_eq_right facts.2] at run
  exact shiftDefault eq ht run fr

theorem shiftBinary (eq : priority ch = CPU.widen (level op)) (ht : s.get .X1 = CPU.widen ch)
    (tag : s.get .X8 = CPU.widen top) (levelOK : 31 ≤ top.toNat ∧ top.toNat < 39)
    (le : precedence top.toNat + 1 ≤ rank op) : ShiftPath op s := by
  obtain ⟨a,fr,start⟩ := Stack.pendingPath tag (by omega)
  rw [ite_eq_left levelOK] at start
  obtain ⟨q,fq,tag,run⟩ := Incoming.decideNext ((fr.reg _ (by decide)).trans ht)
    ((fr.reg _ (by decide)).trans tag)
  rw [stronger eq levelOK le] at run
  exact ⟨q,(fr.weaken (by decide)).trans (fq.weaken (by decide)),
    (tag (present eq)).trans eq,(start.add run).extend (by decide)⟩

end

/-! Every scope admits the same left operand representation at the
start of a shift. Only the instruction count to reach it varies. -/

section
variable {ch top : UInt8}

def Shift (w shadow : Spec.Workspace) (env : Runtime) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (dst : Int64) (st : Stack) (n : Nat) (xs : Code)
    (v : Datum) (op : Infix) (gas : Nat) (m : MachineState) :=
  ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs textpc%L.priority_8 t u ∧
    ValueAt st.floor n t u.data v ∧ t.get .X5 = CPU.widen (level op) ∧
    Console.cycle .terminal (gas+46) (.running none m) = Console.cycle .terminal g (.running none u)

theorem shiftPending (h : Top w env shadow r loc lines last dst (st.push top) n xs textpc%L.atomReady s m)
    (val : ValueAt st.floor n s m.data v) (gas : Nat)
    (path : ∀ a : CPU.State, a.get .X1 = CPU.widen (head xs) → a.get .X8 = CPU.widen top → ShiftPath op a) :
    Shift w shadow env r loc lines last dst (st.push top) n xs v op gas m := by
  obtain ⟨q,a,before,ret,tag,x⟩ := Stack.peek h val (gas+39)
  obtain ⟨t,ft,assigned,run⟩ := path q before.cursor.head tag
  obtain ⟨g,u,le,last,kept,y⟩ := before.machine.walk run gas
  exact ⟨g,t,u,le,before.move ft last kept,ret.keep ft kept,assigned,x.trans y⟩

theorem shift (h : Top w env shadow r loc lines last dst st n xs textpc%L.atomReady s m)
    (val : ValueAt st.floor n s m.data v) (scope : Scope st prec)
    (eq : priority (head xs) = CPU.widen (level op)) (le : prec ≤ rank op) (gas : Nat) :
    Shift w shadow env r loc lines last dst st n xs v op gas m := by
  cases scope with
  | outer empty =>
    obtain ⟨t,ft,assigned,run⟩ := Empty.check (b := head xs) (by rw [h.stack.top,empty];rfl) h.cursor.head
    rw [ite_eq_right (present eq)] at run
    obtain ⟨g,u,le,last,kept,y⟩ := h.machine.walk (run.extend (by decide : 37 ≤ 46)) gas
    exact ⟨g,t,u,le,h.move ft last kept,val.keep ft kept,(assigned (present eq)).trans eq,y⟩
  | argument st =>
    apply shiftPending h val gas
    intro a ch tag
    obtain ⟨q,fr,run⟩ := Stack.pendingPath tag (by decide)
    rw [ite_eq_right (by decide : ¬(31 ≤ (0 : UInt8).toNat ∧ (0 : UInt8).toNat < 39))] at run
    exact shiftDefault eq ch run fr
  | sign st b sign => exact shiftPending h val gas fun _ ch t => shiftSign eq ch t sign le
  | group st b tag => exact shiftPending h val gas fun _ ch t => shiftGroup eq ch t tag
  | binary st b tag => exact shiftPending h val gas fun _ ch t => shiftBinary eq ch t tag le

end

/-! A weak incoming operator returns to the enclosing parse. For a
tighter operator, reach the packed save site and normalize the right input. -/

def following (w : Spec.Workspace) (fuel prec : Nat) (v : Datum) (op : Infix)
    (xs : Code) : Spec.Action (Datum × Code) := do
  let (b,rest) ← parse w fuel (rank op+1) xs
  Spec.Expression.more w fuel prec (← Spec.Expression.apply op v b) rest

theorem normalize (found : Found r xs op tail ys) :
    following w fuel prec v op tail = following w fuel prec v op (args ys) := by
  have eq : parse w fuel (rank op+1) tail = parse w fuel (rank op+1) (args ys) := by
    cases fuel with
    | zero => rw [parse,parse] <;> simp
    | succ i => rw [parse,parse,found.input.spaces,found.trimmed]
  rw [following,following,eq]

def PushCase (P : Invariant) : Prop :=
  ∀ fuel, (∀ i ≤ fuel, Parse P i) → (∀ i < fuel, More P i) →
    ∀ {w shadow env r loc lines last dst st n zs xs ys prec s m v op gas}
      (pending : Spec.Pending) (k : Success),
    Scope st prec → st.room zs → Consumed zs xs → Input r ys → Consumed xs ys →
    Symbols op xs ys →
    Top w env shadow r loc lines last dst st n xs textpc%L.priority_8 s m →
    ValueAt st.floor n s m.data v → s.get .X5 = CPU.widen (level op) →
    4 * (args xs).length ≤ fuel → budget st xs ≤ gas + 46 →
    Parsed P w shadow r loc lines last dst st zs prec pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (following w fuel prec v op (args ys)) k)
      (Console.cycle .terminal gas (.running none m))

theorem enter (push : PushCase P) : InfixCase P := by
  intro fuel sub earlier w shadow env r loc lines last dst st n zs xs prec s m v gas pending k scope
    room used h val depth enough active cont
  obtain ⟨op,tail,ys,found⟩ := decode h.input active
  rw [Spec.Expression.more,found.source]
  by_cases weak : rank op < prec
  · have done : Finished prec xs := by
      right
      rw [found.level_eq,widen_nat]
      exact weak
    simp only [weak,ite_true]
    exact cont used done h val enough
  simp only [weak,ite_false]
  have pay : 46 ≤ gas := by unfold budget at enough;omega
  obtain ⟨left,rfl⟩ := splitGas gas 46
  obtain ⟨g,t,u,le,atSave,out,tag,x⟩ := shift h val scope found.level_eq (by omega) left
  change Matches (Related P) (perform .terminal _ loc env (following w fuel prec v op tail) k) _
  rw [normalize found,x]
  exact push fuel sub earlier pending k scope room used found.input found.used found.symbols atSave
    out tag depth (by omega) cont

/-! Isolate the typed operation from parsing, the stack protocol, and evaluation of the next operand. -/

variable {i : Nat} {word : Word} {left right : Datum}

def Result (P : Invariant) (w shadow : Spec.Workspace)
    (r : Fragment) (loc : Option Nat) (lines : List Spec.Line) (last : Nat) (dst : Int64)
    (st : Stack) (n : Nat) (xs : Code) (pending : Spec.Pending) (k : Action.Done Datum) : Prop :=
  ∀ {env s m v gas}, Top w env shadow r loc lines last dst st n xs textpc%L.atomReady s m →
    ValueAt st.floor n s m.data v → budget st xs ≤ gas →
    Matches (Related P) (k env (env.state w pending) v)
      (Console.cycle .terminal gas (.running none m))

def Apply (P : Invariant) : Prop :=
  ∀ {w shadow env r loc lines last dst st a n xs s m left right op gas}
    (pending : Spec.Pending) (k : Action.Done Datum),
    Top w env shadow r loc lines last dst st n xs textpc%L.reduceTyped s m →
    ValueAt st.floor a s m.data left → Right a n s m.data right →
    s.get .X8 = CPU.widen (byte op) → a ≤ n → budget st xs + 31882 ≤ gas →
    Result P w shadow r loc lines last dst st n xs pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.apply op left right) k)
      (Console.cycle .terminal gas (.running none m))

theorem budget_save (st : Stack) (v : Datum) (word : Word) (n : Nat) (op : Infix) (xs : Code) :
    budget (save st v word n op) xs = budget st xs + 32000 := by
  simp only [budget,save,prior,Stack.push]
  omega

theorem operands (h : Top w env shadow r loc lines last dst (save st left word a op) n xs
      textpc%L.atomReady s m)
    (val : ValueAt a n s m.data right) (limits : Bounds st left word a)
    (done : Finished (rank op+1) xs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs textpc%L.reduceTyped t u ∧
      ValueAt st.floor a t u.data left ∧ Right a n t u.data right ∧ t.get .X8 = CPU.widen (byte op) ∧
      a ≤ n ∧ Console.cycle .terminal (gas+118) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨i,b,c,lo,before,ret,x⟩ := reduce h val done (gas+73)
  obtain ⟨j,rfl⟩ := splitGas i 72
  obtain ⟨k,t,q,le,middle,lhs,rhs,tag,count,y⟩ := restore before ret limits j
  obtain ⟨g,rfl⟩ := splitGas k 1
  obtain ⟨u,last,kept,z⟩ := middle.machine.step (textstep%L.sumReduce_52 t) g
  have fr : Frame t t [] := Frame.refl
  exact ⟨g,t,u,by omega,middle.move fr last kept,lhs.keep fr kept,rhs.keep fr kept,tag,count,
    (x.trans y).trans z⟩

end Binary
end GWBasic.Proofs.Text.Expression
