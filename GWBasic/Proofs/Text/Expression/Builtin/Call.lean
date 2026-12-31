import GWBasic.Proofs.Text.Expression.Builtin.Source
import GWBasic.Proofs.Text.Expression.Builtin.Context
import GWBasic.Proofs.Text.Expression.Calls.Punctuation
import GWBasic.Proofs.Text.Expression.Select

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState)
open Interactive.Entry.Flow (packed head size)
open Statement (Fragment Cursor delimiter)
open Control (Tokens Correction)
open Spec (Code spaces Datum)
open Spec.Session (perform)
open Control.Reference (keep)
open Spec.Expression (parse primary)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat} {a n : Nat} {c : Char} {v : Datum}
  {fuel : Nat} {pending : Spec.Pending} {k : Success} {st : Stack} {b : UInt8}

namespace Builtin

variable {next : Int64} {zs tail : Code} {f : Fn}

/-! Separate the first recursive parse from the continuation in each GW-BASIC function. -/

section
open Spec.Expression (call closing unary repeatCharacter)
open Spec.Action (expect)

def multiple : Fn → Bool
  | .string | .mid => true
  | _ => false

def afterFirst (w : Spec.Workspace) (fuel : Nat) (f : Fn) (v : Datum) (rest : Code) :
    Spec.Action (Datum × Code) := do
  match f with
  | .string =>
    let count ← v.natural 255
    let .char ',' :: more := rest | throw (.basic .syntaxError)
    let (a, tail) ← parse w fuel 0 more
    return (← repeatCharacter count a, ← closing tail)
  | .mid =>
    let .char ',' :: more := rest | throw (.basic .syntaxError)
    let text ← v.string
    let (i, tail) ← parse w fuel 0 more
    let start ← i.natural 255
    expect (start > 0) .illegal
    let (count, after) ← match tail with
      | .char ',' :: t => do
        let (a, endPos) ← parse w fuel 0 t
        pure (← a.natural 255, endPos)
      | _ => pure (255, tail)
    return (.str (((text.drop (start-1)).take count).copy), ← closing after)
  | _ =>
    let tail ← closing rest
    return (← unary f.name v, tail)

theorem callAs (valid : Tokens xs) (input : Input r (spaces xs)) :
    openCall w (fuel+1) f (.char '(' :: args xs) =
      (parse w fuel 0 (args (spaces xs)) >>= fun (v,rest) => afterFirst w fuel f v rest) := by
  change call w (fuel+1) f.name (args xs) = _
  rw [call,parse_trim w fuel 0 valid input]
  cases f <;> rfl

end

/-! Save the caller, skip the function keyword, and select the dollar suffix check. -/

section
open Calls (Space)
open Temps (skipCost)
open Control.Path (nextRegs exec)
open Control.Path renaming more → silent
open Interactive.Entry hiding exec more

private theorem more {t : CPU.State} {pc dst : Int64} {gas : Nat} {s : CPU.State}
    (step : Block.atInstruction pc s = .ok (.internal,located dst t))
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) : exec (gas+1) pc s = exec gas dst t :=
  silent step (by simp [Control.Path.region,plain])

verify_text L.callFunction_16 .. L.callFunction_52

private def suffixCases : List Test.Case := [
  ⟨.eq,200,textpc%L.stringSuffix⟩,⟨.eq,201,textpc%L.stringSuffix⟩,
  ⟨.eq,206,textpc%L.stringSuffix⟩,⟨.ne,208,textpc%L.functionOpen⟩]

private theorem checks : Test.Checks exec .X3 textpc%L.stringSuffix textpc%L.callFunction_24 suffixCases := by
  text_chain L.callFunction_24 to L.stringSuffix

def entry (f : Fn) : Int64 := if f.dollar then textpc%L.stringSuffix else textpc%L.functionOpen

theorem enter (h : Top w env shadow r loc lines last dst st n (f.token :: xs) textpc%L.callFunction s m)
    (gas : Nat) :
    ∃ c : Context st dst f, ∃ g t u, gas ≤ g ∧
      Top w env shadow r loc lines last dst c.stack n (spaces xs) (entry f) t u ∧
      Console.cycle .terminal (gas+8+skipCost xs+5) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have dep := h.depth
  let c : Context st dst f := ⟨st.sp-80,s.get .X2,s.get .X28,s.get .X30,by omega,
    h.stack.native.upper,fun i v mem => (h.stack.native.saved i v mem).1,
    h.machine.rep.safe.link,h.machine.rep.safe.lr,h.link,h.saved.reg⟩
  have offset := c.offset
  have lo : 196608 ≤ c.p := by omega
  have sp : Space m.data (c.p+80) := by rw [offset];exact Space.live h
  have fn : s.get .X1 = CPU.widen f.byte := by rw [←f.head_eq xs];exact h.cursor.head
  obtain ⟨b,hb,sb,kb,saved,x⟩ := c.save h.machine sp lo rfl h.stack.top rfl rfl fn (gas+8+skipCost xs+1)
  let a := s.put .X3 (s.get .X1)
  have fa : Frame s a [.X3] := Frame.refl.put (by decide)
  obtain ⟨d,hd,kd,y⟩ := hb.step (textstep%L.callFunction_16 s) (gas+8+skipCost xs)
  have cur : Cursor last (f.byte::packed xs) a := by
    have old := keep h.cursor fa
    cases f <;> exact old
  obtain ⟨t,u,ft,last',look,ku,z⟩ := hd.next h.input.toTail.toTokens.tail cur
    (dst := textpc%L.callFunction_24) (textstep%L.callFunction_20 a) (gas+8)
  have ft' : Frame s t (.X3::nextRegs) := (fa.weaken (by decide)).trans (ft.weaken (by decide))
  obtain ⟨input,used⟩ := token h.input
  have high := kd.trans ku
  have active := Calls.enter h ft' last' (sb.keep high) (kb.trans (.upper high)) (by omega) (by omega)
    (saved.keep lo high) f.reserve input used look
  have code : t.get .X3 = CPU.widen f.byte := by rw [ft.reg _ (by decide)];simp [get_put,fn]
  obtain ⟨q,fq,path⟩ := Path.test checks t
  have route : Test.select textpc%L.stringSuffix (CPU.widen f.byte) suffixCases = entry f := by cases f <;> rfl
  rw [code,route] at path
  obtain ⟨g,v,le,hv,kv,final⟩ := last'.walk path gas
  have res := active.move fq hv kv
  have ready : Top w env shadow r loc lines last dst c.stack n (spaces xs) (entry f) q v :=
    {res with
      stack := ⟨res.stack.bytes,res.stack.top,res.stack.floor,res.stack.saved,res.stack.native⟩
      saved := res.saved.free (fun _ _ _ _ => rfl) (.same rfl)}
  exact ⟨c,g,q,v,le,ready,x.trans (y.trans (z.trans final))⟩

end

/-! The opening parenthesis is mandatory. A successful call enters the argument parser with its own zero delimiter. -/

section
open Temps (skipCost)

variable {c : Context st dst f} {target : Int64}

verify_text L.functionOpen .. L.functionOpen_12

def After (P : Invariant) (f : Fn) : Prop :=
  ∀ {w shadow env r loc lines last target dst st n xs ys s m v gas fuel}
    (c : Context st dst f) (pending : Spec.Pending) (k : Success),
    Parse P fuel →
    Consumed xs ys →
    Top w env shadow r loc lines last target c.stack n ys textpc%L.functionOpen_16 s m →
    ValueAt st.floor n s m.data v → 4 * (args ys).length + 2 ≤ fuel →
    budget st ys + f.reserve + 596 ≤ gas → Next P w shadow r loc lines last dst st xs pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (afterFirst w fuel f v (args ys)) k) (Console.cycle .terminal gas (.running none m))

theorem openParen (repair : Correction P) (after : After P f)
    (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (used : Consumed zs xs)
    (h : Top w env shadow r loc lines last dst c.stack n xs textpc%L.functionOpen s m)
    (depth : 4 * (args zs).length ≤ fuel+1) (enough : budget st xs + 2 ≤ gas)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (openCall w (fuel+1) f (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,_,_,top,eq⟩ := Calls.check h 40 textpc%L.functionOpen_8
    (textstep%L.functionOpen _) (fun a => textstep%L.functionOpen_4 a) i
  rw [eq]
  by_cases ok : head xs = 40
  case neg =>
    rw [ite_eq_right ok] at top
    have no : ¬∃ ts, args xs = .char '(' :: ts := mt (h.input.toTail.toTokens.begins 40).mpr ok
    rw [openCall]
    · exact top.active.syntaxError repair pending (by unfold budget at enough;omega)
    · exact fun ts e => no ⟨ts,e⟩
  rw [ite_eq_left ok] at top
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char '(' :: ts := Control.Path.symbol h.input.toTail.toTokens ok
  obtain ⟨input,paren,start⟩ := h.input.punct (by decide)
  have pay := Calls.price st h.input paren
  have length := paren.shorter
  have := used.shorter
  obtain ⟨j,rfl⟩ := splitGas i (skipCost ts)
  obtain ⟨a,b,_,_,ready,step⟩ := Calls.advance top (by decide)
    (next := textpc%L.functionOpen_12) (textstep%L.functionOpen_8 _) j
  rw [step,start,callAs h.input.toTail.toTokens.tail input,Action.bind]
  apply Calls.argument sub pending _ ready (Calls.room h.room paren)
    (next := textpc%L.functionOpen_16) (textstep%L.functionOpen_12 _)
    (by omega) (by rw [c.credit];have := f.reserve_le;omega)
  intro env' ys n' s' m' v g consumed parsed held bound
  rw [c.credit] at bound
  exact after c pending k sub ((used.trans paren).trans consumed) parsed held
    (by have := consumed.shorter;omega) bound cont

end

/-! Check the dollar suffix for CHR$, STRING$, MID$ and STR$ before evaluating any argument. -/

open Temps (skipCost)

variable {c : Context st dst f}

verify_text L.stringSuffix .. L.stringSuffix_8

theorem suffix (repair : Correction P) (after : After P f) (sub : Parse P fuel)
    (pending : Spec.Pending) (k : Success) (used : Consumed zs xs)
    (h : Top w env shadow r loc lines last dst c.stack n xs (entry f) s m)
    (depth : 4 * (args zs).length ≤ fuel+1) (enough : budget st xs + 4 ≤ gas)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (start w (fuel+1) f (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  cases test : f.dollar with
  | false =>
    rw [entry,test] at h
    unfold start
    rw [test]
    exact openParen repair after sub pending k used h depth (by omega) cont
  | true =>
    rw [entry,ite_eq_left test] at h
    obtain ⟨i,rfl⟩ := splitGas gas 2
    obtain ⟨t,u,_,_,top,eq⟩ := Calls.check h 36 textpc%L.stringSuffix_8
      (textstep%L.stringSuffix _) (fun a => textstep%L.stringSuffix_4 a) i
    unfold start
    rw [eq,test,ite_eq_left rfl]
    by_cases ok : head xs = 36
    case neg =>
      rw [ite_eq_right ok] at top
      have no : ¬∃ ts, args xs = .char '$' :: ts := mt (h.input.toTail.toTokens.begins 36).mpr ok
      split
      · rename_i e;exact False.elim (no ⟨_,e⟩)
      · exact top.active.syntaxError repair pending (by unfold budget at enough;omega)
    rw [ite_eq_left ok] at top
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char '$' :: ts := Control.Path.symbol h.input.toTail.toTokens ok
    obtain ⟨_,dollar,first⟩ := h.input.punct (by decide)
    have pay := Calls.price st h.input dollar
    obtain ⟨j,rfl⟩ := splitGas i (skipCost ts)
    obtain ⟨a,b,_,_,ready,step⟩ := Calls.advance top (by decide)
      (next := textpc%L.functionOpen) (textstep%L.stringSuffix_8 _) j
    rw [step,first]
    change Matches _ (perform _ _ _ _ (openCall _ _ _ (spaces (args ts))) _) _
    rw [←trimmed h.input.toTail.toTokens.tail]
    exact openParen repair after sub pending k (used.trans dollar) ready depth (by omega) cont

theorem call (repair : Correction P) (after : After P f) (sub : ∀ i ≤ fuel, Parse P i)
    (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n (f.token :: xs) textpc%L.callFunction s m)
    (depth : 4 * (args (f.token :: xs)).length ≤ fuel) (enough : budget st (f.token :: xs) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st (f.token :: xs) pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (primary w (fuel+1) (args (f.token :: xs))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨_,used⟩ := token h.input
  have := used.shorter
  cases fuel with
  | zero => omega
  | succ fuel =>
    have pay : budget st (spaces xs) + 4 + 8 + skipCost xs + 5 ≤ gas := by
      have := h.input.toTail.toTokens.tail.length
      unfold budget at enough ⊢
      rw [show size (f.token::xs) = size xs + 1 from rfl] at enough
      unfold skipCost;omega
    obtain ⟨i,rfl⟩ := splitGas gas (8+skipCost xs+5)
    obtain ⟨c,g,t,u,le,top,eq⟩ := enter h i
    rw [←Nat.add_assoc,←Nat.add_assoc,eq,source h.input]
    exact suffix repair after (sub _ (by omega)) pending k used top depth (by omega) cont

end Builtin
end GWBasic.Proofs.Text.Expression
