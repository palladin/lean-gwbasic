import GWBasic.Proofs.Text.LineInput.Lookup
import GWBasic.Proofs.Text.Expression.LiteralSource

namespace GWBasic.Proofs.Text.LineInput

open Core AArch64 Interactive
open Control (Tokens)
open Interactive.Entry (Frame get_put compared compared_eq)
open Kraken.AArch64 (MachineData MachineState XReg)
open Spec (Code spaces Symbol)
open Expression.Temps (At)
open Expression.Symbols
open Interactive.Entry.Flow (packed size)
open Expression (args rest trimmed sameRest)
open Spec.Session (perform lift)
open Entry (encoded)
open Expression.Literal (quote Span charBytes)

variable {w : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {loc : Option Nat} {lines : List Spec.Line} {gas n a last : Nat} {b : UInt8}
  {q : Word} {xs ys : Code} {pending : Spec.Pending} {bs : List UInt8} {reg : XReg} {v : CPU.State}
  {sym : Symbol} {ix : List Nat} {addr : Nat} {prompt : String} {raw tail : Code} {cs : List Char}
  {closed : Bool}

/-! Relate the LINE INPUT action to its three parsing decisions. A valid prompt must be followed by a semicolon. An omitted prompt starts the same target lookup immediately. -/

def run (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  perform .terminal (env.state w pending) loc env (Spec.Session.linePrompt w (args xs))
    fun e st v => .pure (.next (context e st v.1 v.2.1 v.2.2.1 ⟨loc,rest xs,lines⟩ v.2.2.2 ⟨.editing,[]⟩))

def clause (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  let check := fun msg raw => perform .terminal (env.state w pending) loc env (Spec.Expression.target w raw)
    (Assignment.resolveTarget w loc (request loc lines msg) (rest xs))
  match args xs with
  | .char '"' :: chars =>
    let prompt := chars.takeWhile (· != quote)
    match spaces (chars.drop (prompt.length+1)) with
    | .char ';' :: more => check (Spec.expand prompt) (spaces more)
    | _ => lift env (Spec.report .terminal (env.state w pending) loc .syntaxError)
  | raw => check "" raw

theorem clauseEq (tokens : Tokens xs) :
    run w env pending loc lines (.keyword .input :: xs) =
      clause w env pending loc lines (spaces xs) := by
  have a : args (.keyword .input :: xs) = .keyword .input :: args xs := rfl
  have b : rest (.keyword .input :: xs) = rest xs := rfl
  rw [run,clause,a,b,trimmed tokens,sameRest tokens,Spec.Session.linePrompt]
  dsimp only
  generalize spaces (args xs) = raw
  split
  case' h_1 =>
    simp only [quote]
    split
    case' h_1 => rename_i eq;rw [eq]
    case h_2 =>
      rename_i miss
      split
      · exact False.elim (miss _ (by assumption))
      · rfl
  all_goals simp only [Action.bind,Action.pure]
  all_goals
    congr 1
    funext e st target
    obtain ⟨sym,ix,ys⟩ := target
    cases lookup : (sym.scalar ix).isNone <;>
      simp only [Assignment.resolveTarget,Assignment.ignoreCell,lookup,Bool.false_eq_true,ite_true,ite_false,
        Action.bind,Action.pure,request,Spec.Action.expect]
    case' true =>
      congr 1
      funext d u pair
    all_goals
      cases sym.kind <;> simp only [Option.isNone_none,Option.isNone_some,ite_true,
        Bool.false_eq_true,ite_false,Action.pure,Action.write] <;> rfl

theorem plain (no : ¬∃ ts, args xs = quote :: ts) :
    clause w env pending loc lines xs = resolve w env pending loc lines "" xs := by
  rw [clause]
  split
  · exact False.elim (no ⟨_,by assumption⟩)
  · rfl

def suffix (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (prompt : String) (xs : Code) :=
  match args xs with
  | .char ';' :: more => perform .terminal (env.state w pending) loc env (Spec.Expression.target w (spaces more))
      (Assignment.resolveTarget w loc (request loc lines prompt) (rest xs))
  | _ => lift env (Spec.report .terminal (env.state w pending) loc .syntaxError)

theorem quoted (span : Span cs closed ys) (valid : Tokens ys) :
    clause w env pending loc lines (quote :: Expression.Literal.text cs closed ys) =
      suffix w env pending loc lines (String.ofList cs) (spaces ys) := by
  have a : args (quote :: Expression.Literal.text cs closed ys) = quote :: Expression.Literal.text cs closed (args ys) :=
    congrArg Prod.fst span.split
  have b : rest (quote :: Expression.Literal.text cs closed ys) = rest ys := by rw [rest,span.split]
  obtain ⟨first,last⟩ := Expression.Literal.fields span
  rw [clause,suffix,a,b,trimmed valid,sameRest valid]
  simp only [first,List.length_map,last,Expression.Literal.raw]
  split
  · rename_i eq;rw [eq];rfl
  · rename_i miss
    split
    · exact False.elim (miss _ (by assumption))
    · rfl

/-! The prompt scanner advances X4 without changing X1. A zero before the closing quote branches to the syntax diagnostic. -/

section
open Expression (PointerAt)

verify_text L.promptByte .. L.promptByte
verify_text L.promptByte_12 .. L.promptByte_16

abbrev scanRegs : List XReg := [.X0,.X4]

theorem scanByte (h : At n textpc%L.promptByte_4 s m) (cur : PointerAt last bs s) (gas : Nat) :
    ∃ t u, Frame s t [.X0] ∧ At n (if bs.headD 0 = 0 then textpc%L.syntax else textpc%L.promptByte_12) t u ∧
      t.get .X0 = CPU.widen (bs.headD 0) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have addr : s.get .X25 + s.get .X4 = .ofNat 64 (last-bs.length) := by
    rw [show s.get .X25 = 0#64 from h.rep.safe.base,BitVec.zero_add,cur.ptr]
  have first : s.read (.ofNat 64 (last-bs.length)) = bs.headD 0 := by
    cases bs <;> exact (bytesAt.cons.mp cur.data).1
  obtain ⟨a,ha,ka,ea⟩ := lowLoad (reg:=.X0) h addr (by have := cur.fits;omega) first (gas+1)
  obtain ⟨u,hu,ku,eu⟩ := ha.branch false .X0 "syntax" textpc%L.syntax gas
  have test : Control.ZeroBranch.take false ((s.put .X0 (CPU.widen (bs.headD 0))).get .X0) = true ↔ bs.headD 0 = 0 := by
    rw [get_put,ite_eq_left rfl]
    exact (by decide +kernel : ∀ b : UInt8, Control.ZeroBranch.take false (CPU.widen b) = true ↔ b = 0) _
  simp only [test] at hu
  exact ⟨_,_,Frame.refl.put (by decide),hu,by simp [get_put],ka.trans ku,ea.trans eu⟩

theorem quoteTest (h : At n textpc%L.promptByte_12 s m) (byte : s.get .X0 = CPU.widen b) (gas : Nat) :
    ∃ t u, Frame s t [] ∧ At n (if b = 34 then textpc%L.lineSuffix else textpc%L.promptByte) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let c := compared s .X0 34
  obtain ⟨a,ha,ka,ea⟩ := h.step (textstep%L.promptByte_12 _) (gas+1)
  obtain ⟨u,hu,ku,eu⟩ := ha.step (textstep%L.promptByte_16 c) gas
  have test : (!c.equal) = true ↔ b ≠ 34 := by
    rw [compared_eq,byte]
    exact (by decide +kernel : ∀ b : UInt8, (!(CPU.widen b == 34)) = true ↔ b ≠ 34) _
  simp only [test,ite_not] at hu
  exact ⟨_,_,Frame.refl.cmp,hu,ka.trans ku,ea.trans eu⟩

theorem scanStep (h : At n textpc%L.promptByte s m) (cur : PointerAt last (b::bs) s) (gas : Nat) :
    ∃ t u, Frame s t [.X4] ∧ At n textpc%L.promptByte_4 t u ∧ PointerAt last bs t ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨u,hu,ku,eu⟩ := h.step (textstep%L.promptByte _) gas
  have len := cur.size
  rw [List.length_cons] at len
  have plus : last - (b::bs).length + 1 = last - bs.length := by rw [List.length_cons];omega
  exact ⟨_,_,Frame.refl.put (by decide),hu,⟨cur.fits,by omega,by rw [←plus];exact (bytesAt.cons.mp cur.data).2.same rfl,
    by rw [get_put,ite_eq_left rfl,cur.ptr,←plus,BitVec.ofNat_add];rfl⟩,ku,eu⟩

end

/-! Each ordinary prompt character costs five instructions. A closing quote ends the scan at the same token as the source parser. -/

open Expression (PointerAt)
open Expression.Literal (ending)
open Interactive.Entry.Store (printable_byte)

theorem character {c : Char} (ok : Entry.Store.Printable c) (inside : c ≠ '"') :
    c.toNat.toUInt8 ≠ 0 ∧ c.toNat.toUInt8 ≠ 34 := by
  have eq := printable_byte ok
  constructor
  · intro zero
    rw [zero] at eq
    have := ok.1
    change 0 = c.toNat at eq
    omega
  · intro stop
    rw [stop] at eq
    exact inside (Char.ext (UInt32.toNat_inj.mp eq.symm))

theorem scan (h : At n textpc%L.promptByte_4 s m)
    (cur : PointerAt last (charBytes cs ++ packed (ending closed ys)) s)
    (span : Span cs closed ys) (gas : Nat) :
    ∃ k t u, gas ≤ k ∧ Frame s t scanRegs ∧ At n (if closed then textpc%L.lineSuffix else textpc%L.syntax) t u ∧
      PointerAt last (packed (ending closed ys)) t ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+5*cs.length+4) (.running none m) = Console.cycle .terminal k (.running none u) := by
  induction cs generalizing s m with
  | nil =>
    cases closed with
    | false =>
      obtain rfl := span.final rfl
      obtain ⟨t,u,fr,last',_,ku,eu⟩ := scanByte h cur (gas+2)
      rw [ite_eq_left (by rfl)] at last'
      exact ⟨_,_,_,Nat.le_add_right _ _,fr.weaken (by decide),last',cur.keep fr,ku,eu⟩
    | true =>
      obtain ⟨t,a,fr,ha,byte,ka,ea⟩ := scanByte h cur (gas+2)
      rw [ite_eq_right (by exact nofun)] at ha
      obtain ⟨q,u,fq,hu,ku,eu⟩ := quoteTest (b:=34) ha byte gas
      rw [ite_eq_left rfl] at hu
      exact ⟨gas,q,u,Nat.le_refl _,(fr.weaken (by decide)).trans (fq.weaken (by decide)),hu,
        (cur.keep fr).keep fq,ka.trans ku,ea.trans eu⟩
  | cons c cs ih =>
    let k := gas+5*cs.length+4
    change PointerAt last (c.toNat.toUInt8 :: (charBytes cs ++ packed (ending closed ys))) s at cur
    obtain ⟨nz,plain⟩ := character (span.printable c (by simp)) (span.inside c (by simp))
    obtain ⟨v,a,fr,ha,byte,ka,ea⟩ := scanByte h cur (k+3)
    rw [List.headD_cons,ite_eq_right nz] at ha
    obtain ⟨q,d,fq,hd,kd,ed⟩ := quoteTest (b:=c.toNat.toUInt8) ha byte (k+1)
    rw [ite_eq_right plain] at hd
    obtain ⟨z,e,fz,he,next,ke,ee⟩ := scanStep hd ((cur.keep fr).keep fq) k
    obtain ⟨g,t,u,left,ft,last',ptr,ku,eu⟩ := ih he next span.tail
    have frame : Frame s z scanRegs :=
      ((fr.weaken (by decide)).trans (fq.weaken (by decide))).trans (fz.weaken (by decide))
    rw [List.length_cons,show gas+5*(cs.length+1)+4 = k+3+2 by unfold k;omega]
    exact ⟨g,t,u,left,frame.trans ft,last',ptr,ka.trans (kd.trans (ke.trans ku)),
      ea.trans (ed.trans (ee.trans eu))⟩

theorem encodedPrompt (span : Span cs closed ys) :
    encoded (String.ofList cs) = charBytes cs ∧ 34 ∉ charBytes cs := by
  induction cs with
  | nil => exact ⟨rfl,by simp [charBytes]⟩
  | cons c cs ih =>
    obtain ⟨bytes,clear⟩ := ih span.tail
    have ok := span.printable c (by simp)
    have ne := (character ok (span.inside _ (by simp))).2
    rw [String.ofList_cons,Entry.encoded_append,Entry.Display.singleton ok.2,bytes]
    exact ⟨rfl,fun mem => (List.mem_cons.mp mem).elim (Ne.symm ne) clear⟩

end GWBasic.Proofs.Text.LineInput
