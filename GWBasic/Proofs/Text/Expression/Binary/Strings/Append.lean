import GWBasic.Proofs.Text.Expression.Binary.Strings.Capacity
import GWBasic.Proofs.Text.Control.Messages

/-! Successful concatenation replaces just the left result. Earlier slots remain available to enclosing expressions. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Strings

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared byte_widen)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code)
open Spec.Expression (Infix)
open Spec.Session (perform)
open High (Mapped HasByte writeByte)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {p q : Word} {b : UInt8} {x y : String} {op : Infix}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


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

end GWBasic.Proofs.Text.Expression.Binary.Strings
