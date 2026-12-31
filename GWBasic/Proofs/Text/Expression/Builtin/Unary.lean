import GWBasic.Proofs.Text.Expression.Builtin.Waiting
import GWBasic.Proofs.Text.Expression.Calls.Restore

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Flow (packed head)
open Statement (Fragment body Cursor)
open Control (Correction)
open Spec (Code spaces Datum)
open Temps (At)
open Spec.Session (perform)
open Control.Reference (keep)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs : Code} {P : Invariant} {last : Nat} {a n : Nat} {v : Datum} {fuel : Nat}
  {pending : Spec.Pending} {k : Success} {st : Stack} {b : UInt8}

namespace Builtin

open Calls (Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)

variable {next : Int64} {zs tail : Code} {f : Fn} {c : Context st dst f} {target : Int64}

/-! Reload X2 and X6, restore both links and release the entire 80-byte frame. -/

verify_text L.functionDone_24 .. L.functionDone_24

abbrev restoredRegs : List XReg := [.X2,.X6,.X28,.X30]

theorem release (c : Context st dst f) (h : At n textpc%L.functionDone_12 s m)
    (sp : Space m.data c.p) (saved : SavedSlots m.data c.p c.slots) (gas : Nat) :
    ∃ t u, Frame s t restoredRegs ∧ At n textpc%L.atomReady t u ∧ Space u.data st.sp ∧
      Calls.Preserved st.sp m.data u.data ∧ t.get .X6 = .ofNat 64 (64000+st.bytes.length) ∧
      CPU.returnPC t .X28 = dst ∧ t.get .X2 = c.two ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let op : Word := .ofNat 64 (64000+st.bytes.length)
  have offset := c.offset
  have two : Slot m.data c.p c.two := (saved _ _ (by simp [Context.slots])).2.2
  have six : Slot m.data (c.p+8) op := (saved _ _ (by simp [Context.slots,op])).2.2
  obtain ⟨b,hb,kb,eb⟩ := Calls.two h sp .X2 .X6 0 two six (gas+3)
  have sb := sp.keep kb
  have slots := saved.keep sp.lower kb
  have outer : Slot b.data (c.p+16) c.outer := (slots _ _ (by simp [Context.slots])).2.2
  have lr : Slot b.data (c.p+24) c.lr := (slots _ _ (by simp [Context.slots])).2.2
  obtain ⟨d,hd,kd,ed⟩ := Calls.links hb sb 16 outer lr c.link c.safe (gas+2)
  have sd := sb.keep kd
  let t := (((s.put .X2 c.two).put .X6 op).put .X28 c.outer).put .X30 c.lr
  have high : c.p+80 ≤ 262144 := by rw [offset];exact c.upper
  obtain ⟨e,he,se,ke,_,ee⟩ := Calls.adjust (cap := st.sp) hd sd (by have := sd.lower;omega) high
    (by have := sd.aligned;omega) (Calls.add sd 80 textpc%L.functionDone_20) (gas+1)
  obtain ⟨u,last',ku,eu⟩ := he.step (textstep%L.functionDone_24 t) gas
  have fr : Frame s t restoredRegs := by
    unfold t
    repeat' first | exact Frame.refl | apply Frame.put | decide
  rw [offset] at se
  refine ⟨t,u,fr,last',se.keep ku,((Calls.Preserved.upper (kb.trans kd)).trans ke).trans (.upper ku),
    ?_,?_,by simp [t,get_put],eb.trans (ed.trans (ee.trans eu))⟩
  · simp [t,get_put,op]
  · unfold CPU.returnPC
    simp only [t,get_put,reduceCtorEq,ite_false,ite_true]
    exact c.target

/-! Consume the closing parenthesis and resume the expression with the complete outer frame and the returned value. -/

section
verify_text L.functionDone .. L.functionDone_8

theorem resume (h : Waiting w env shadow r loc lines last c n (.char ')' :: xs) textpc%L.functionDone_8 s m)
    (val : ValueAt st.floor n s m.data v) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last dst st n (spaces xs) textpc%L.atomReady t u ∧
      ValueAt st.floor n t u.data v ∧
      Console.cycle .terminal (gas+4+skipCost xs) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨input,used,_⟩ := h.input.punct (by decide)
  have cur : Cursor last (41::packed xs) s := h.cursor
  obtain ⟨a,b,fa,atB,look,kb,first⟩ := h.machine.next h.input.toTail.toTokens.tail cur
    (dst := textpc%L.functionDone_12) (textstep%L.functionDone_8 _) (gas+4)
  have sp := h.space
  obtain ⟨t,u,ft,last',sp',kept,ptr,ret,two,exit⟩ :=
    release c atB (sp.keep kb) (h.saved.keep sp.lower kb) gas
  have fr : Frame s t (nextRegs ++ restoredRegs) :=
    (fa.weaken (by decide)).trans (ft.weaken (by decide))
  have k := (Calls.Preserved.upper kb).trans kept
  have := used.shorter
  have := h.capacity
  have := h.depth
  refine ⟨t,u,⟨h.ok,input,h.source.keep fr,k.active h.active fr last' sp',keep look ft,
    last'.area.count,by omega,Calls.restore (slots:=c.slots) (cost:=f.reserve)
      ⟨h.stack.bytes,h.stack.top,h.stack.floor,h.stack.saved,h.stack.native⟩ c.older sp' k fr.mem ptr,?_,ret,by omega,
    ⟨fun x eq => two.trans (c.caller x eq),
      fun b a eq => ⟨(h.caller.history b a eq).1,(h.caller.history b a eq).2.trans k.fields (.same fr.mem)⟩⟩⟩,
    k.valueAt val fr,first.trans exit⟩
  have := h.room
  unfold Stack.room at *
  omega

open Interactive.Entry (compared compared_eq)

theorem checkEnd (h : Waiting w env shadow r loc lines last c n xs textpc%L.functionDone s m)
    (val : ValueAt st.floor n s m.data v) (gas : Nat) :
    ∃ t u, Waiting w env shadow r loc lines last c n xs
      (if head xs = 41 then textpc%L.functionDone_8 else textpc%L.syntax) t u ∧
      ValueAt st.floor n t u.data v ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := compared s .X1 41
  obtain ⟨a,ha,ka,x⟩ := h.machine.step (textstep%L.functionDone s) (gas+1)
  obtain ⟨u,hu,ku,y⟩ := ha.step (textstep%L.functionDone_4 t) gas
  have eq : (!t.equal) = true ↔ head xs ≠ 41 := by
    simp only [t,compared_eq,h.cursor.head,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (Interactive.Entry.Scan.byte_eq (v := 41))
  simp only [eq,ite_not] at hu
  have fr : Frame s t [] := Frame.refl.cmp
  exact ⟨t,u,h.move fr hu (ka.trans ku),val.keep fr (ka.trans ku),x.trans y⟩

end

/-! Finish a successful function body, or report a missing parenthesis with every earlier effect preserved. -/

section
open Spec.Expression (closing)

def close (v : Datum) (xs : Code) : Spec.Action (Datum × Code) := do
  return (v, ← closing xs)

theorem finish (repair : Correction P) (pending : Spec.Pending) (k : Success) (used : Consumed zs xs)
    (h : Waiting w env shadow r loc lines last c n xs textpc%L.functionDone s m)
    (val : ValueAt st.floor n s m.data v) (enough : budget st xs ≤ gas + 300000)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (close v (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have minGas : 2028135 ≤ gas := by unfold budget at enough;omega
  obtain ⟨i,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,top,value,eq⟩ := checkEnd h val i
  rw [eq]
  by_cases ok : head xs = 41
  case neg =>
    rw [ite_eq_right ok] at top
    have no : ¬∃ ts, args xs = .char ')' :: ts := mt (h.input.toTail.toTokens.begins 41).mpr ok
    rw [close,closing]
    · exact top.active.syntaxError repair pending (by omega)
    · exact fun ts e => no ⟨ts,e⟩
  rw [ite_eq_left ok] at top
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ')' :: ts := Control.Path.symbol h.input.toTail.toTokens ok
  obtain ⟨_,paren,first⟩ := h.input.punct (by decide)
  have pay := Calls.price st h.input paren
  obtain ⟨j,rfl⟩ := splitGas i (4+skipCost ts)
  obtain ⟨a,b,ready,held,step⟩ := resume top value j
  rw [←Nat.add_assoc,step,first,close,closing,←trimmed h.input.toTail.toTokens.tail]
  exact cont (used.trans paren) ready held (by omega)

end

/-! Unary functions validate the closing parenthesis before applying their type and range checks. -/

variable {done : Action.Done Datum}

def Result (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) {st : Stack} {dst : Int64} {f : Fn} (c : Context st dst f)
    (xs : Code) (pending : Spec.Pending) (done : Action.Done Datum) : Prop :=
  ∀ {env n s m v gas}, Waiting w env shadow r loc lines last c n xs textpc%L.functionDone s m →
    ValueAt st.floor n s m.data v → budget st xs ≤ gas + 300000 →
    Matches (Related P) (done env (env.state w pending) v) (Console.cycle .terminal gas (.running none m))

def Unary (P : Invariant) (f : Fn) : Prop :=
  ∀ {w shadow env r loc lines last target dst st n xs s m v gas}
    (c : Context st dst f) (pending : Spec.Pending) (done : Action.Done Datum),
    Top w env shadow r loc lines last target c.stack n xs (site f) s m →
    ValueAt st.floor n s m.data v → head xs = 41 → budget st xs + f.reserve + 575 ≤ gas →
    Result P w shadow r loc lines last c xs pending done →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.unary f.name v) done) (Console.cycle .terminal gas (.running none m))

theorem unary (repair : Correction P) (simple : multiple f = false) (op : Unary P f) :
    Operation P f := by
  intro w shadow env r loc lines last target dst st n zs xs s m v gas fuel c pending k
    _ used h val arity _ enough cont
  have ok : head xs = 41 := arity.resolve_left (by rw [simple];decide)
  obtain ⟨ts,eq⟩ : ∃ ts, args xs = .char ')' :: ts := (h.input.toTail.toTokens.begins 41).mp ok
  have order : afterFirst w fuel f v (args xs) =
      (Spec.Expression.unary f.name v >>= fun a => close a (args xs)) := by
    rw [single simple,eq]
    rfl
  rw [order,Action.bind]
  apply op c pending _ h val ok enough
  intro env' n' s' m' v' g waiting held le
  exact finish repair pending k used waiting held le cont

end Builtin
end GWBasic.Proofs.Text.Expression
