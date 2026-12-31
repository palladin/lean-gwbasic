import GWBasic.Proofs.Text.Conditional.Nesting
import GWBasic.Proofs.Text.Conditional.Arm
import GWBasic.Proofs.Text.Control.NextChar
import GWBasic.Proofs.Text.Expression.Length
import GWBasic.Proofs.Text.Statement.Data
import GWBasic.Proofs.Interactive.Addition.Result
import GWBasic.Proofs.Text.Evaluation.Check
import GWBasic.Proofs.Text.Listing.Correction

namespace GWBasic.Proofs.Text.Conditional

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas encoded compared compared_eq)
open Interactive.Entry.Flow (packed head size head_cons)
open Statement (Cursor Fragment body)
open Record (unpack)
open Spec (Code spaces Token Keyword Value)
open Kraken.AArch64 (MachineState)
open Control (Active SourceAt Tokens)
open Expression (Input extendStep)
open Interactive.Entry.Packed (Holds)
open Spec.Session (lift)
open Interactive.Entry.Store.Extended (tag)
open Expression renaming Path → Steps
open Interactive.Entry.Flow.Conditional (depth found alternative_cons depth_le)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat} {xs : Code} {dst : Int64}
  {P : Invariant} {i n : Nat} {b : UInt8} {r : Fragment} {pending : Spec.Pending} {x : Token}
  {c : Char} {value : Value} {key : Keyword}

/-! Scanning an unselected arm finds the matching ELSE at depth zero or reaches the end of the line. -/

section
open Control.Path (reach callNext)

theorem alternative (a : Tokens (x::xs)) (n : Nat) :
    Spec.alternative n (unpack (x::xs)) =
      if found n x then unpack (spaces xs) else Spec.alternative (depth n x) (unpack xs) := by
  cases x with
  | char c =>
    have plain : ∀ t ∈ Record.expandByte c, ∃ d, t = .char d := by
      have all : ∀ b : UInt8, ∀ t ∈ Record.expandByte (Char.ofNat b.toNat),
          (match t with | .char _ => true | _ => false) = true := by decide +kernel
      specialize all c.toNat.toUInt8
      rw [Statement.char_code a.ok] at all
      intro t m
      specialize all _ m
      cases t <;> first | contradiction | exact ⟨_,rfl⟩
    change Spec.alternative n (Record.expandByte c ++ unpack xs) = _
    rw [ite_eq_right (by simp [found] : ¬found n (.char c))]
    generalize Record.expandByte c = ts at plain ⊢
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨d,rfl⟩ := plain t (by simp)
      rw [List.cons_append,alternative_cons]
      exact ih (fun u m => plain u (by simp [m]))
  | keyword k =>
    change Spec.alternative n (.keyword k :: unpack xs) = _
    rw [alternative_cons,a.tail.source]
  | _ => exact alternative_cons _ _ _

theorem skipped (a : Tokens (x::xs)) (cur : Cursor stop (packed (x::xs)) s) :
    ∃ t, Steps 13 textpc%L.skipArm s textpc%L.findElse t ∧
      Frame s t Control.Stack.scanRegs ∧ Cursor stop (packed xs) t := by
  obtain ⟨t,path,fr,last⟩ := Control.Stack.skipToken a.ok cur textpc%L.skipArm_4
  exact ⟨t,((Expression.Path.step (textstep%L.skipArm s)).add path).add
      (.step (textstep%L.skipArm_4 t)),fr,last⟩

theorem findElse (a : Tokens xs) (suf : List.IsSuffix xs r.encoded.body)
    (src : SourceAt w shadow r s loc lines stop)
    (h : Active w env shadow loc lines textpc%L.findElse s m)
    (cur : Cursor stop (packed xs) s) (count : s.get .X6 = .ofNat 64 n)
    (small : n+xs.length ≤ 65535) (pending : Spec.Pending) (enough : 1620000+23*xs.length ≤ gas) :
    Matches (Related P) (lift env (Spec.takeArm .terminal (env.state w pending)
        ⟨loc,[],lines⟩ (Spec.alternative n (unpack xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  induction xs generalizing s m n gas with
  | nil =>
    have path := steps% L.findElse .. L.findElse_4 from s
    rw [ite_eq_left (by rw [compared_eq,beq_iff_eq];exact cur.head)] at path
    obtain ⟨k,le,steps⟩ := path
    obtain ⟨j,rfl⟩ := splitGas gas (0+k)
    have fr : Frame s (compared s .X1 0) [] := Frame.refl.cmp
    obtain ⟨u,last,run⟩ := reach h fr (steps 0) j
    rw [run]
    have input : Input r [] := ⟨⟨a,suf,trivial⟩,⟨0,false,[],by simp [Interactive.Entry.Store.Text],rfl⟩,by simp⟩
    have empty : Spec.alternative n (unpack []) = [] := by cases n <;> rfl
    rw [empty]
    exact inlineArm input (src.keep fr) last (cur.keep fr) pending (by omega)
  | cons x xs ih =>
    rw [List.length_cons] at small enough
    obtain ⟨t,⟨k,le,steps⟩,fr,num⟩ := nesting a cur count (by omega)
    obtain ⟨j,rfl⟩ := splitGas gas (0+k)
    obtain ⟨u,last,run⟩ := reach h fr (steps 0) j
    have next := Control.Reference.keep cur fr
    rw [run,alternative a]
    by_cases hit : found n x
    · rw [ite_eq_left hit] at last ⊢
      obtain ⟨rfl,rfl⟩ := hit
      have input := afterKey suf a
      change Cursor stop (keywordByte .otherwise :: packed xs) t at next
      have lead := Interactive.Entry.leading_le (packed xs)
      have bound : size xs ≤ 1275 := by
        obtain ⟨pre,split⟩ := suf.trans r.suffix
        have all := Statement.code_bound r.origin
        rw [Statement.code,←split,List.flatMap_append,List.flatMap_cons,
          List.length_append,List.length_append] at all
        unfold size packed;omega
      obtain ⟨g,b,z,lo,arm,fb,after,step⟩ := callNext last next
        (dst:=textpc%L.selectedArm) (textstep%L.elseArm _) (gas:=j) (need:=1600000)
        (by change (packed xs).length ≤ 1275 at bound;omega)
      rw [a.tail.bytes] at after
      rw [step]
      exact takeArm input ((src.keep fr).keep fb) arm after pending lo
    rw [ite_eq_right hit] at last ⊢
    obtain ⟨v,⟨i,lt,path⟩,fv,tail⟩ := skipped a next
    obtain ⟨g,rfl⟩ := splitGas j (0+i)
    obtain ⟨b,active,eq⟩ := reach last fv (path 0) g
    rw [eq]
    exact ih a.tail ((List.suffix_cons _ _).trans suf) ((src.keep fr).keep fv) active tail
      ((fv.reg _ (by decide)).trans num) (by have := depth_le n x;omega) (by omega)

end

/-! The same mantissa test distinguishes zero for integers, singles and doubles. -/

verify_text L.ifCmd .. L.condition_8

theorem isZero (val : Holds s value) : s.get .X17 = 0 ↔ value.isZero = true := by
  rw [Interactive.Entry.Arithmetic.eqZero]
  have mag := val.2
  cases value with
  | integer z =>
    rw [mag.2,Value.isZero,beq_iff_eq,Int.natAbs_eq_zero]
  | single f | double f => rw [Interactive.Entry.Packed.Number.mantissa mag]; simp [Value.isZero,Spec.MBF.magnitude]

theorem condition (a : Input r xs) (src : SourceAt w shadow r s loc lines stop)
    (h : Active w env shadow loc lines textpc%L.condition s m)
    (cur : Cursor stop (packed xs) s) (val : Holds s value)
    (pending : Spec.Pending) (enough : 1700000 ≤ gas) :
    Matches (Related P) (lift env (Spec.takeArm .terminal (env.state w pending)
        ⟨loc,[],lines⟩ (if value.isZero then Spec.alternative 0 (unpack xs) else unpack xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  have cmp : Frame s (compared s .X17 0) [] := Frame.refl.cmp
  have test : (compared s .X17 0).equal = true ↔ value.isZero = true := by
    rw [compared_eq,beq_iff_eq,isZero val]
  have path := steps% L.condition .. L.condition_4 from s
  by_cases zero : value.isZero = true
  · rw [ite_eq_right (by simp; exact test.mpr zero)] at path
    have fr : Frame s ((compared s .X17 0).put .X6 0) [.X6] := (cmp.weaken (by decide)).put (by decide)
    obtain ⟨k,le,code⟩ := extendStep path (textstep%L.condition_8 _)
    obtain ⟨j,rfl⟩ := splitGas gas (0+k)
    obtain ⟨u,last,run⟩ := Control.Path.reach h fr (code 0) j
    rw [ite_eq_left zero,run]
    have len : xs.length ≤ 1275 := Nat.le_trans (Statement.Data.tokens_le xs) a.bytes
    exact findElse a.toTail.toTokens a.suffix (src.keep fr) last (Control.Reference.keep cur fr)
      (n:=0) (by simp [get_put]) (by omega) pending (by omega)
  rw [ite_eq_left (by simp; exact Bool.eq_false_iff.mpr (mt test.mp zero))] at path
  obtain ⟨k,le,code⟩ := path
  obtain ⟨j,rfl⟩ := splitGas gas (0+k)
  obtain ⟨u,last,run⟩ := Control.Path.reach h cmp (code 0) j
  rw [ite_eq_right zero,run]
  exact takeArm a (src.keep cmp) last (cur.keep cmp) pending (by omega)

/-! A condition accepts THEN and the abbreviated IF … GOTO form. Only THEN is consumed before selecting the arm. -/

open Evaluation (Focus)

theorem leadingKey (a : Tokens xs) : head xs = keywordByte key ↔ ∃ ts, xs = .keyword key :: ts := by
  cases xs with
  | nil =>
    have hi := Interactive.Entry.Flow.high_keyword key
    exact iff_of_false (by change ¬(0 : UInt8) = keywordByte key;intro eq;rw [←eq] at hi;contradiction) (by simp)
  | cons t xs =>
    rw [head_cons]
    change tag t = _ ↔ _
    rw [tagKeyword a]
    simp

private theorem invalid (a : Tokens xs) (state : Spec.State) (pos : Spec.Cursor) (value : Value)
    (noGoto : head xs ≠ keywordByte .goTo) (noThen : head xs ≠ keywordByte .thenDo) :
    Spec.chooseArm .terminal state pos value (unpack xs) =
      Spec.report .terminal state pos.line .syntaxError := by
  cases xs with
  | nil => rfl
  | cons t xs =>
    cases t with
    | keyword k => cases k <;> first | rfl | exact absurd rfl noGoto | exact absurd rfl noThen
    | char c =>
      obtain ⟨x,ts,e,_⟩ := Statement.expanded_head a.ok
      have all : ∀ b : UInt8, ∀ t ∈ Record.expandByte (Char.ofNat b.toNat),
          (match t with | .char _ => true | _ => false) = true := by decide +kernel
      specialize all c.toNat.toUInt8
      rw [Statement.char_code a.ok] at all
      have first := all x (by change x ∈ Record.unpackToken (.char c);rw [e];simp)
      change Spec.chooseArm _ _ _ _ (Record.unpackToken (.char c) ++ unpack xs) = _
      rw [e,List.cons_append]
      cases x <;> first | contradiction | rfl
    | _ => rfl

theorem choose (h : Focus w env shadow r loc lines stop n xs textpc%L.ifCmd_16 s m)
    (val : Holds s value) (pending : Spec.Pending) (enough : 2100000 ≤ gas) :
    Matches (Related P) (lift env (Spec.chooseArm .terminal (env.state w pending)
        ⟨loc,[],lines⟩ value (unpack xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,fr,last,run⟩ := h.test (keywordByte .goTo) textpc%L.condition textpc%L.ifCmd_24
    (textstep%L.ifCmd_16 _) (fun a => textstep%L.ifCmd_20 a) j
  rw [run]
  by_cases go : head xs = keywordByte .goTo
  · rw [ite_eq_left go] at last
    obtain ⟨ts,rfl⟩ := (leadingKey h.input.toTail.toTokens).mp go
    exact condition last.input last.source last.active last.cursor (val.frame fr) pending (by omega)
  rw [ite_eq_right go] at last
  obtain ⟨g,rfl⟩ := splitGas j 2
  obtain ⟨b,v,fb,target,step⟩ := last.require (keywordByte .thenDo) textpc%L.ifCmd_32
    (textstep%L.ifCmd_24 _) (fun a => textstep%L.ifCmd_28 a) g
  rw [step]
  by_cases yes : head xs = keywordByte .thenDo
  · rw [ite_eq_left yes] at target
    obtain ⟨ts,rfl⟩ := (leadingKey h.input.toTail.toTokens).mp yes
    have cur : Cursor stop (keywordByte .thenDo :: packed ts) b := target.cursor
    have lead := Interactive.Entry.leading_le (packed ts)
    have len := cur.size
    rw [List.length_cons] at len
    have := cur.fits
    obtain ⟨k,d,z,lo,arm,fd,next,path⟩ := Control.Path.callNext target.active cur
      (dst:=textpc%L.condition) (textstep%L.ifCmd_32 _) (gas:=g) (need:=1700000) (by omega)
    have a := h.input.toTail.toTokens
    rw [a.tail.bytes] at next
    rw [path]
    change Matches _ (lift env (Spec.takeArm .terminal (env.state w pending)
      ⟨loc,[],lines⟩ (if value.isZero then Spec.alternative 0 (spaces (unpack ts)) else spaces (unpack ts)))) _
    rw [a.tail.source]
    exact condition (afterKey h.input.suffix a) (target.source.keep fd) arm next
      (((val.frame fr).frame fb).frame fd) pending lo
  rw [ite_eq_right yes] at target
  rw [invalid h.input.toTail.toTokens _ _ _ go yes]
  exact target.active.syntaxError Control.Repair.correction pending (by omega)

end GWBasic.Proofs.Text.Conditional
