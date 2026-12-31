import GWBasic.Proofs.Text.Expression.Binary.Strings.Copy
import GWBasic.Proofs.Text.Control.Messages
import GWBasic.Proofs.Text.Expression.Binary.Strings.Relation
import GWBasic.Proofs.Text.Control.Failure

namespace GWBasic.Proofs.Text.Expression.Binary.Strings

open Core AArch64 Interactive
open Control (Correction)
open Interactive.Entry (Frame get_put splitGas compared get_compared byte_widen)
open Kraken.AArch64 (MachineState)
open Control.Path renaming more → silent
open Temps (At Kept)
open Spec (Datum Relation Code)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {pc dst : Int64} {a n i j gas : Nat} {q : Word}
  {b : UInt8} {x y : String} {op : Infix} {w shadow : Spec.Workspace} {env : Runtime}
  {loc : Option Nat} {lines : List Spec.Line} {last : Nat} {st : Stack} {r : Statement.Fragment}
  {xs : Code} {pending : Spec.Pending} {P : Invariant} {k : Action.Done Datum} {rel : Relation}

/-! Reject combined lengths above 255 before the first write. Store a valid length and move to the end of the left operand. -/

verify_text L.concatenate .. L.concatenate_8
verify_text L.concatenate_16 .. L.concatenate_16

theorem capacity (h : At n textpc%L.concatenate s m)
    (pair : Pair a n s m.data x y) (gas : Nat) :
    ∃ t u, Frame s t [.X0] ∧ At n (if x.length+y.length > 255 then textpc%L.longString
      else textpc%L.concatenate_12) t u ∧ CPU.PreservesUpper m.data u.data ∧
      t.get .X0 = .ofNat 64 (x.length+y.length) ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let c := s.put .X0 (s.get .X21 + (s.get .X22 <<< 0))
  let t := compared c .X0 256
  have sum : t.get .X0 = .ofNat 64 (x.length+y.length) := by
    simp [t,c,get_put,get_compared,pair.len,pair.size,BitVec.ofNat_add]
  have ge : t.ge = true ↔ x.length+y.length > 255 := by
    change decide (256#64 ≤ t.get .X0) = true ↔ _
    rw [decide_eq_true_eq,sum,BitVec.le_def,BitVec.toNat_ofNat]
    have := pair.left.short
    have := pair.right.short
    change 256 ≤ (x.length+y.length) % 2^64 ↔ _
    omega
  have path := ((silent (gas := 2) (textstep%L.concatenate s)).trans
    (silent (gas := 1) (textstep%L.concatenate_4 c))).trans
    (silent (gas := 0) (textstep%L.concatenate_8 t))
  simp only [ge] at path
  obtain ⟨u,last,k,eq⟩ := h.path path gas
  exact ⟨t,u,(Frame.refl.put (by decide)).cmp,last,k,sum,eq⟩

theorem start (h : At n textpc%L.concatenate_12 s m)
    (pair : Pair a n s m.data x y) (fit : x.length + y.length ≤ 255)
    (val : s.get .X0 = .ofNat 64 (x.length+y.length)) (gas : Nat) :
    ∃ t u, Frame s t [.X19] ∧ At n textpc%L.copyOperand t u ∧ Kept a m.data u.data ∧
      Registers t (s.get .X17) (s.get .X16) x y.length ∧
      Fill u.data (s.get .X17) (s.get .X16) x y y.length ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have small := pair.left.slot
  have pos := address_eq small
  have lo : Temps.start a ≤ (address (s.get .X17)).toNat := by
    have := pair.first;unfold Temps.start;omega
  have addr : s.get .X19 + BitVec.ofInt 64 (0 : Int64).toInt = address (s.get .X17) := by
    rw [pair.dest];simp
  have byte : CPU.byte (s.get .X0) = (x.length+y.length).toUInt8 := by
    rw [val,←fromByte (by omega : x.length+y.length < 256),byte_widen]
  have act := Temps.storeByte (pc := textpc%L.concatenate_12) (h.rep.state.data.pc s.pc)
    addr byte ⟨_,pair.left.length⟩
  obtain ⟨next,kept,first⟩ := h.save lo (by omega) act (gas+1)
  have fill := Fill.start pair.left pair.right pair.apart (by omega)
  obtain ⟨u,last,k,second⟩ := next.step (textstep%L.concatenate_16 s) gas
  refine ⟨_,u,Frame.refl.put (by decide),last,kept.trans (.upper k),?_,fill.keep k,first.trans second⟩
  constructor <;> simp [get_put,pair.dest,pair.src,pair.len,pair.size,cell]

/-! Successful concatenation replaces just the left result. Earlier slots remain available to enclosing expressions. -/

theorem append (h : Top w env shadow r loc lines last dst st n xs textpc%L.concatenate_12 s m)
    (pair : Pair st.floor n s m.data x y) (fit : x.length + y.length ≤ 255)
    (val : s.get .X0 = .ofNat 64 (x.length+y.length)) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last dst st n xs textpc%L.atomReady t u ∧
      ValueAt st.floor n t u.data (.str (x++y)) ∧
      Console.cycle .terminal (gas+1+5*y.length+2) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  obtain ⟨c,b,fc,hb,kb,reg,fill,first⟩ := start h.machine pair fit val (gas+1+5*y.length)
  obtain ⟨t,u,ft,last,kt,out,second⟩ := copy hb reg fill gas
  have fr : Frame s t [.X0,.X19,.X22] := (fc.weaken (by decide)).trans (ft.weaken (by decide))
  have kept := kb.trans (kt.earlier pair.first)
  refine ⟨t,u,⟨h.ok,h.input,h.source.keep fr,kept.active fr h.active last,
    Control.Reference.keep h.cursor fr,last.area.count,h.capacity,?_,h.room,?_,h.depth,h.saved.frame fr (.kept kept)⟩,
    ⟨.str ((fr.reg _ (by decide)).trans pair.tag) ?_,?_⟩,first.trans second⟩
  · refine ⟨h.stack.bytes.same fr.mem,(fr.reg _ (by decide)).trans h.stack.top,h.stack.floor,?_,h.stack.native.keep kept⟩
    intro i str mem
    obtain ⟨lt,slot⟩ := h.stack.saved i str mem
    exact ⟨lt,kept.string lt slot⟩
  · unfold CPU.returnPC;rw [fr.reg _ (by decide)];exact h.link
  · rw [fr.reg _ (by decide)];exact out
  · intro _ _;rw [fr.reg _ (by decide)]
    exact ⟨pair.first,Nat.lt_trans pair.apart pair.last⟩

theorem concatenate (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.concatenate s m)
    (pair : Pair st.floor n s m.data x y) (enough : budget st xs + 1281 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.apply (.arithmetic .plus) (.str x) (.str y)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 3
  obtain ⟨q,b,fr,after,upper,len,eq⟩ := capacity h.machine pair g
  have top := h.move fr after upper
  rw [eq,Spec.Expression.apply]
  by_cases large : x.length+y.length > 255
  · rw [ite_eq_left large] at top
    simp only [large,ite_true]
    exact Control.Messages.longString.message top.active pending (by
      change 148+3*15 ≤ g;unfold budget at enough;omega)
  rw [ite_eq_right large] at top
  simp only [large,ite_false]
  have short := pair.right.short
  obtain ⟨i,rfl⟩ := splitGas g (1+5*y.length+2)
  obtain ⟨t,u,ready,out,run⟩ := append top (pair.keep fr upper) (by omega) len i
  rw [←Nat.add_assoc,←Nat.add_assoc,run]
  exact cont ready out (by omega)

/-! Return the BASIC truth value for every relation and pair of strings. -/

section
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended.Arithmetic.Comparison (stringRelation)

variable {c : Char}

verify_text L.stringRelation .. L.stringRelation_4

theorem beginScan (h : At n textpc%L.stringRelation s m) (pair : Pair a n s m.data x y)
    (gas : Nat) :
    ∃ t u, Frame s t [.X5,.X8] ∧ At n textpc%L.compareBytes t u ∧
      Scan t u.data (s.get .X17) (s.get .X16) 0 x.toList y.toList ∧
      t.get .X5 = s.get .X8 ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let c := s.put .X5 (s.get .X8)
  let t := c.put .X8 0
  have run := (silent (gas := 1) (textstep%L.stringRelation s)).trans
    (silent (gas := 0) (textstep%L.stringRelation_4 c))
  obtain ⟨u,last,k,eq⟩ := h.path run gas
  have fr : Frame s t [.X5,.X8] := by unfold t c;keep_registers
  refine ⟨t,u,fr,last,⟨suffix (pair.left.keep k),suffix (pair.right.keep k),?_,
    (fr.reg _ (by decide)).trans pair.dest,(fr.reg _ (by decide)).trans pair.src,?_,?_⟩,?_,k,eq⟩
  · simp [t,get_put]
  · rw [fr.reg _ (by decide),pair.len,String.length_toList,Nat.zero_add]
  · rw [fr.reg _ (by decide),pair.size,String.length_toList,Nat.zero_add]
  · simp [t,c,get_put]

theorem comparison (h : Top w env shadow r loc lines last dst st n xs textpc%L.stringRelation s m)
    (pair : Pair st.floor n s m.data x y) (tag : s.get .X8 = CPU.widen (byte (.arithmetic (.test rel))))
    (enough : budget st xs + 2824 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.apply (.arithmetic (.test rel)) (.str x) (.str y)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have short : x.toList.length < 256 := by rw [String.length_toList];exact pair.left.short
  obtain ⟨j,rfl⟩ := splitGas gas (11*x.toList.length+4+2)
  obtain ⟨c,b,fc,hb,scan,reg,kb,one⟩ := beginScan h.machine pair (j+11*x.toList.length+4)
  obtain ⟨i,t,u,le,ft,last,upper,two⟩ := compareBytes hb scan j
  have top := (h.move fc hb kb).move ft last upper
  have code := (ft.reg .X5 (by decide)).trans (reg.trans tag)
  rw [String.compare_toList_toList] at top
  have dec := stringRelation (compare x y) code (by omega : budget st xs+13 ≤ i)
  rw [←Nat.add_assoc,←Nat.add_assoc,one,two]
  cases dec with
  | @ok g v lo fv held path =>
    have final : region.cut textpc%L.atomReady = true := by decide +kernel
    obtain ⟨z,rep,kept,_,same⟩ := Block.reaches (region := region) top.machine.rep
      (path.trans (Block.exit final g v))
    have endAt : At n textpc%L.atomReady v z := ⟨rep,top.machine.area.upper kept⟩
    rw [same]
    exact cont (top.move fv endAt kept) ⟨.num held,fun _ => nofun⟩ lo

end

/-! String operands on the non-logical path either concatenate, compare or raise a type error. -/

theorem correct (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.stringLeft_8 s m)
    (lhs : ValueAt st.floor a s m.data (.str x)) (rhs : Right a n s m.data (.str y))
    (tag : s.get .X8 = CPU.widen (byte op)) (notAnd : op ≠ .andBits) (notOr : op ≠ .orBits)
    (enough : budget st xs + 2839 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.apply op (.str x) (.str y)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 15
  obtain ⟨g,t,u,le,top,pair,code,eq⟩ := select h lhs rhs tag i
  have room : 2000000 ≤ g := by unfold budget at enough;omega
  rw [eq]
  cases op with
  | andBits => exact False.elim (notAnd rfl)
  | orBits => exact False.elim (notOr rfl)
  | power => exact top.active.fail repair .typeMismatch pending room
  | arithmetic ar =>
    cases ar with
    | plus => exact concatenate pending k top pair (by omega) cont
    | test rel => exact comparison (rel := rel) top pair code (by omega) cont
    | minus | times | divide | quotient | modulo =>
      exact top.active.fail repair .typeMismatch pending room

end GWBasic.Proofs.Text.Expression.Binary.Strings
