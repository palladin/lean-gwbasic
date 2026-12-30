import GWBasic.Proofs.Text.Conditional.Condition
import GWBasic.Proofs.Text.Evaluation.Check
import GWBasic.Proofs.Text.Listing.Correction

/-! A condition accepts THEN and the abbreviated IF … GOTO form. Only THEN is consumed before selecting the arm. -/

namespace GWBasic.Proofs.Text.Conditional

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas encoded read_put compared compared_ge leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}

open Control (Active Live SourceAt Tail Tokens)
open Expression (Input)
open Control.Path (exec more)
open Statement (Rest)
variable {i n : Nat} {b : UInt8} {r : Fragment} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Spec.Parser (skipSeparators)
open Spec (Token Keyword Value)
open Screen (Aligned)
open Interactive.Entry.Flow (space_free reference_none)
open Interactive.Entry.Packed (Holds)
open Spec.Session (lift)
open Interactive.Entry (get_compared)
open Interactive.Entry.Flow (head_cons Shape ContextMode)
open Interactive.Entry.Store.Extended (width tag tag_ok)
open Expression (extendStep)
open Expression renaming Path → Steps
variable {x : Token} {q : ContextMode} {c : Char}
variable {value : Value} {key : Keyword}
open Interactive.Entry.Flow.Conditional (depth found alternative_cons depth_le)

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
