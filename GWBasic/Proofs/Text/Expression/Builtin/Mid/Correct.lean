import GWBasic.Proofs.Text.Expression.Builtin.Mid.Result

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Flow (head)
open Statement (Fragment)
open Control (Tokens Correction)
open Spec (Code spaces Datum)
open Spec.Session (perform)
open Control.Reference (keep)
open Spec.Expression (parse)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat} {a n : Nat} {v : Datum} {fuel : Nat}
  {pending : Spec.Pending} {k : Success} {st : Stack} {b : UInt8}

namespace Builtin

open Temps (skipCost)

variable {next : Int64} {rs : List XReg} {zs tail : Code} {target : Int64} {x : String} {i : Word}

namespace Mid

open Temps (ptr)

variable {j count first : Nat} {e : MachineData} {c : Context st dst .mid}

/-! MID$ requires a positive start. The optional third expression is evaluated only after that check. -/

section
open Spec.Action (expect)
open Spec.Expression (closing)

def ending (w : Spec.Workspace) (fuel : Nat) (x : String) (first : Nat) (xs : Code) :
    Spec.Action (Datum × Code) := do
  let (count, after) ← match xs with
    | .char ',' :: t => do
      let (a, endPos) ← parse w fuel 0 t
      pure (← a.natural 255, endPos)
    | _ => pure (255, xs)
  return (.str (((x.drop (first-1)).take count).copy), ← closing after)

theorem noCount (miss : ¬∃ ts, xs = .char ',' :: ts) :
    ending w fuel x first xs = close (.str (((x.drop (first-1)).take 255).copy)) xs := by
  unfold ending
  split
  · exact False.elim (miss ⟨_,rfl⟩)
  · rfl

theorem third (valid : Tokens xs) (input : Input r (spaces xs)) (state : Spec.State) (k : Success) :
    perform .terminal state loc env (ending w fuel x first (.char ',' :: args xs)) k =
      perform .terminal state loc env (Calls.byteAction w fuel (args (spaces xs)))
        (fun e s p => perform .terminal s loc e
          (close (.str (((x.drop (first-1)).take p.1).copy)) p.2) k) := by
  simp only [ending,parse_trim w fuel 0 valid input,Calls.byteAction,close,Action.bind,Action.pure]

def check (w : Spec.Workspace) (fuel : Nat) (x : String) (first : Nat) (xs : Code) :
    Spec.Action (Datum × Code) := do
  expect (first > 0) .illegal
  ending w fuel x first xs

def second (w : Spec.Workspace) (fuel : Nat) (x : String) (xs : Code) : Spec.Action (Datum × Code) := do
  let (arg, tail) ← parse w fuel 0 xs
  let first ← arg.natural 255
  check w fuel x first tail

theorem startCall (valid : Tokens xs) (input : Input r (spaces xs)) :
    afterFirst w fuel .mid v (.char ',' :: args xs) =
      (v.string >>= fun text => second w fuel text (args (spaces xs))) := by
  simp only [afterFirst,parse_trim w fuel 0 valid input]
  rfl

theorem absent (miss : ¬∃ ts, xs = .char ',' :: ts) :
    afterFirst w fuel .mid v xs = throw (.basic .syntaxError) := by
  rw [afterFirst]
  exact fun ts e => miss ⟨ts,e⟩

theorem parseStart (state : Spec.State) (k : Success) :
    perform .terminal state loc env (second w fuel x xs) k =
      perform .terminal state loc env (Calls.byteAction w fuel xs)
        (fun e s p => perform .terminal s loc e (check w fuel x p.1 p.2) k) := by
  rw [second,Calls.byteAction,Action.bind,Action.bind]
  congr 1
  funext e s arg
  cases arg
  simp only [Action.bind]
  rfl

theorem valid (pos : 0 < first) :
    check w fuel x first xs = ending w fuel x first xs := by
  simp only [check,expect,gt_iff_lt,pos,decide_true]
  rfl

end

/-! A second comma selects another byteArgument call. Otherwise the register already contains the default 255. -/

verify_text L.substring_32 .. L.substring_48

theorem limit (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (used : Consumed zs xs) (bounds : Ordered st) (pos : 0 < first) (lo : first ≤ 255)
    (h : Top w env shadow r loc lines last target (withFirst c i x first) n xs textpc%L.substring_32 s m)
    (depth : 4 * (args xs).length + 2 ≤ fuel) (enough : budget st xs + 3 ≤ gas)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (ending w fuel x first (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨l,rfl⟩ := splitGas gas 3
  let q := s.put .X17 255
  let t := Entry.compared q .X1 44
  have fr : Frame s t [.X17] := (Frame.refl.put (by decide)).cmp
  have test : (!t.equal) = true ↔ head xs ≠ 44 := by
    have ch : q.get .X1 = CPU.widen (head xs) := by
      rw [show q.get .X1 = s.get .X1 by simp [q,get_put]];exact h.cursor.head
    simp only [t,Entry.compared_eq,ch,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (show CPU.widen (head xs) = CPU.widen 44 ↔ head xs = 44 from Entry.Scan.byte_eq)
  obtain ⟨a,ha,ka,xa⟩ := h.machine.step (textstep%L.substring_32 s) (l+2)
  obtain ⟨b,hb,kb,xb⟩ := ha.step (textstep%L.substring_36 q) (l+1)
  obtain ⟨u,last',ku,eq⟩ := hb.step (textstep%L.substring_40 t) l
  have top := h.move fr last' ((ka.trans kb).trans ku)
  rw [xa,xb,eq]
  by_cases ok : head xs = 44
  case neg =>
    rw [ite_eq_left (test.mpr ok)] at top
    have no : ¬∃ ts, args xs = .char ',' :: ts := mt (h.input.toTail.toTokens.begins 44).mpr ok
    rw [noCount no]
    exact finishCall repair pending k used top bounds pos lo (Nat.le_refl _) (by simp [t,q,Entry.get_compared,get_put])
      (by omega) cont
  rw [ite_eq_right (by rw [test];exact not_not_intro ok)] at top
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ',' :: ts := Control.Path.symbol h.input.toTail.toTokens ok
  obtain ⟨input,comma,start⟩ := h.input.punct (by decide)
  have pay := Calls.price st h.input comma
  have := comma.shorter
  obtain ⟨j,rfl⟩ := splitGas l (skipCost ts)
  obtain ⟨y,d,_,_,ready,step⟩ := Calls.advance top (by decide)
    (next := textpc%L.substring_48) (textstep%L.substring_44 _) j
  rw [step,start,third h.input.toTail.toTokens.tail input]
  apply Calls.byteArgument repair sub pending _ ready (Calls.room h.room comma)
    (next := textpc%L.substringLength) (textstep%L.substring_48 _)
    (by have := h.depth;omega) (by omega) (by change budget st (spaces ts) + 722 ≤ j;omega)
  intro env' ys n' s' m' v g consumed parsed held small bound
  change budget st ys + 212 ≤ g at bound
  exact finishCall repair pending k ((used.trans comma).trans consumed) parsed bounds pos lo small held
    (by omega) cont

/-! Reject a zero start before requesting or evaluating a third argument. -/

verify_text L.substring_16 .. L.substring_20

theorem indexValue (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (used : Consumed zs xs) (bounds : Ordered st)
    (h : Top w env shadow r loc lines last target (withText c i x) n xs textpc%L.substring_24 s m)
    (reg : s.get .X17 = BitVec.ofNat 64 first) (lo : first ≤ 255)
    (depth : 4 * (args xs).length + 2 ≤ fuel) (enough : budget st xs + 5 ≤ gas)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (check w fuel x first (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨l,rfl⟩ := splitGas gas 2
  obtain ⟨a,ha,ka,xa⟩ := h.machine.branch false .X17 "illegal" textpc%L.illegal (l+1)
  have top := h.move (Frame.refl (rs := [])) ha ka
  rw [xa]
  have zero : Control.ZeroBranch.take false (s.get .X17) = true ↔ first = 0 := by
    rw [reg,Control.ZeroBranch.take,ite_eq_right (by decide),beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat]
    change _ = 0 ↔ _
    omega
  by_cases bad : first = 0
  · rw [ite_eq_left (zero.mpr bad)] at top
    subst first
    exact top.active.fail repair .illegal pending (by unfold budget at enough;omega)
  rw [ite_eq_right (mt zero.mp bad)] at top
  have fit : (withText c i x).sp + 48 + 8 ≤ 262144 := by
    change c.p + 48 + 8 ≤ 262144
    have := c.offset
    have := c.upper
    omega
  obtain ⟨u,last',_,eq⟩ := Calls.remember top 48 .X17 (free _) fit l
  rw [reg] at last'
  rw [eq,valid (by omega)]
  exact limit repair sub pending k used bounds (by omega) lo last' depth (by omega) cont

theorem indexArg (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (used : Consumed zs (.char ',' :: xs)) (bounds : Ordered st)
    (h : Top w env shadow r loc lines last target (withText c i x) n (.char ',' :: xs) textpc%L.substring_16 s m)
    (depth : 4 * (args (.char ',' :: xs)).length + 2 ≤ fuel)
    (enough : budget st (.char ',' :: xs) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (second w fuel x (args (spaces xs))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨_,comma,_⟩ := h.input.punct (by decide)
  have pay := Calls.price st h.input comma
  have := comma.shorter
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨y,d,_,_,ready,step⟩ := Calls.advance h (by decide)
    (next := textpc%L.substring_20) (textstep%L.substring_16 _) j
  rw [step,parseStart]
  apply Calls.byteArgument repair sub pending _ ready (Calls.room h.room comma)
    (next := textpc%L.substring_24) (textstep%L.substring_20 _)
    (by have := h.depth;omega) (by omega) (by change budget st (spaces xs) + 722 ≤ j;omega)
  intro env' ys n' s' m' v g consumed parsed held small bound
  change budget st ys + 212 ≤ g at bound
  exact indexValue repair sub pending k ((used.trans comma).trans consumed) bounds parsed held small
    (by have := consumed.shorter;omega) (by omega) cont

/-! Verify MID$ from the first separator through the return, with and without a count. -/

verify_text L.substring .. L.substring_8

theorem correct (repair : Correction P) : Operation P .mid := by
  intro w shadow env r loc lines last target dst st n zs xs s m v gas fuel c pending k
    sub used h val _ depth enough cont
  obtain ⟨l,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,fr,kept,top,eq⟩ := Calls.check h 44 textpc%L.substring_8
    (textstep%L.substring _) (fun q => textstep%L.substring_4 q) l
  rw [eq]
  by_cases ok : head xs = 44
  case neg =>
    rw [ite_eq_right ok] at top
    have no : ¬∃ ts, args xs = .char ',' :: ts := mt (h.input.toTail.toTokens.begins 44).mpr ok
    rw [absent no]
    exact top.active.syntaxError repair pending (by unfold budget at enough;omega)
  rw [ite_eq_left ok] at top
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ',' :: ts := Control.Path.symbol h.input.toTail.toTokens ok
  obtain ⟨input,_,start⟩ := h.input.punct (by decide)
  rw [start,startCall h.input.toTail.toTokens.tail input,Action.bind]
  have first := val.keep fr kept
  cases first.result with
  | num held =>
    obtain ⟨j,rfl⟩ := splitGas l 3
    obtain ⟨q,b,_,_,run,_,xb⟩ := Pointer.call top.active (dst := textpc%L.substring_12)
      (textstep%L.substring_8 t) j
    have bad : ¬(t.get .X15 == 1) = true := by
      rw [held.width_eq]
      cases Spec.Value.kind _ <;> decide
    rw [ite_eq_right bad] at run
    rw [xb]
    exact run.fail repair .typeMismatch pending (by unfold budget at enough;omega)
  | @str x tag slot =>
    obtain ⟨j,rfl⟩ := splitGas l 7
    obtain ⟨q,b,after,ptr,src,xb⟩ := addressOf top (next := textpc%L.substring_12)
      (textstep%L.substring_8 t) tag slot (j+1)
    have guarded := protect after (first.slot _ rfl).2 src
    have fit : (retain c.stack (t.get .X17) x).sp + 40 + 8 ≤ 262144 := by
      change c.p + 40 + 8 ≤ 262144
      have := c.offset
      have := c.upper
      omega
    obtain ⟨d,hd,_,xd⟩ := Calls.remember guarded 40 .X17 (Repeat.free c 40 (by decide) (by decide)) fit j
    rw [ptr] at hd
    rw [xb,xd]
    have bounds : Ordered st := fun i str mem => (h.stack.saved i str mem).1
    exact indexArg repair sub pending k used bounds hd depth (by omega) cont

end Mid
end Builtin
end GWBasic.Proofs.Text.Expression
