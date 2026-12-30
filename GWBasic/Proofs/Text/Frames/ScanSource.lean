import GWBasic.Proofs.Text.Frames.Loose
import GWBasic.Proofs.Text.Frames.SubDecode
import GWBasic.Proofs.Text.Expression.Quotes
import GWBasic.Proofs.Text.Statement.Data

/-! State the source suffix for each scan mode and justify passing over ordinary text and expanded keywords. -/

namespace GWBasic.Proofs.Text.Control.Stack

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

open Interactive.Entry (Writes)
open Interactive.Entry.Flow.Stack (base count word savedBytes Retains)
open Control.Path (exec more)
open Statement (Rest)
variable {fs : List Spec.Frame} {i j n a cost : Nat} {b : UInt8} {bs : List UInt8}
  {rs : List XReg} {p : Spec.Cursor} {r : Fragment} {v : CPU.State}
variable {f : Spec.Frame} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (mode)
open Interactive.Entry.Flow renaming address → positionOf
variable {row : Nat}
open Spec (Token)
open Interactive.Entry (get_compared)
open Interactive.Entry.Flow (head_cons Shape ContextMode)
open Interactive.Entry.Store.Extended (width tag tag_ok)
open Expression (extendStep)
open Expression renaming Path → Steps
variable {x : Token} {q : ContextMode} {c : Char}

open Spec.Parser (returnPoint)
open Screen (Aligned)
open Expression.Literal (Span text)
open Interactive.Entry.Flow.Lexical (field)

def resumeAt : ContextMode → Code → Code
  | .code => returnPoint false false
  | .quoted => returnPoint false true
  | .fields => returnPoint true false
  | .fieldString => returnPoint true true
  | .remark => fun _ => []

def Track : ContextMode → Code → Prop
  | .code, ts => Loose ts
  | .quoted, ts => ∃ cs closed after, Span cs closed after ∧ ts = text cs closed after
  | .fields, ts => Screen.Fields false ts ∧ Shape .fields (unpack ts)
  | .fieldString, ts => Screen.Fields true ts ∧ Shape .fieldString (unpack ts)
  | .remark, _ => True

def Transition (r : Fragment) (q : ContextMode) (x : Token) (xs : Code) :=
  (nextPC q (head (x::xs)) = textpc%L.saveSub ∧ Rest r (x::xs) (resumeAt q (unpack (x::xs)))) ∨
    ∃ next, nextPC q (head (x::xs)) = skipPC next ∧
      Track next xs ∧ resumeAt q (unpack (x::xs)) = resumeAt next (unpack xs)

theorem plainToken (ok : CodeOK (x::xs)) (safe : Plain x) :
    ∀ t ∈ Record.unpackToken x, Plain t := by
  cases x with
  | char c =>
    change ∀ t ∈ Record.expandByte c, Plain t
    by_cases small : c.toNat ≤ 126
    · rw [Record.expandByte,ite_eq_left small]
      intro t mem
      exact (List.mem_singleton.mp mem).symm ▸ safe
    have all : ∀ b : UInt8, 126 < b.toNat → ∀ t ∈ Record.expandByte (Char.ofNat b.toNat), Plain t := by
      unfold Plain;decide +kernel
    specialize all c.toNat.toUInt8
    rw [Statement.char_code ok,Interactive.Entry.Store.Extended.printable_byte (ok c (by simp))] at all
    exact all (by omega)
  | _ => intro t mem;cases List.mem_singleton.mp mem;exact safe

theorem plainReturn (data quoted : Bool) (all : ∀ t ∈ ys, Plain t) :
    returnPoint data quoted (ys++xs) = returnPoint data quoted xs := by
  induction ys with
  | nil => rfl
  | cons t ys ih =>
    obtain ⟨col,apo,qt,rem,dat⟩ := all t (by simp)
    rw [List.cons_append,returnPoint]
    simpa [col,apo,qt,rem,dat] using ih (fun u m => all u (by simp [m]))

theorem plainPC (a : Tokens (x::xs)) (h : Plain x) : nextPC .code (head (x::xs)) = skipPC .code := by
  rw [head_cons]
  cases x with
  | char c =>
    have all : ∀ b : UInt8, (b.toNat ≤ 126 ∨ Statement.marker b) → b ≠ 0 →
        Plain (.char (Char.ofNat b.toNat)) → nextPC .code b = skipPC .code := by
      unfold Plain;decide +kernel
    specialize all c.toNat.toUInt8
    rw [Statement.char_code a.ok,Interactive.Entry.Store.Extended.printable_byte (a.ok c (by simp))] at all
    exact all (a.known _ (by simp)) (tag_ok a.ok).1 h
  | keyword k =>
    have all : ∀ k : Spec.Keyword, Plain (.keyword k) → nextPC .code (keywordByte k) = skipPC .code := by
      intro key;cases key <;> unfold Plain <;> decide +kernel
    exact all k h
  | numeric v => cases v <;> rfl
  | _ => rfl

theorem codeStep (a : Tokens (x::xs)) (suf : List.IsSuffix (x::xs) r.encoded.body)
    (h : Loose (x::xs)) : Transition r .code x xs := by
  by_cases plain : Plain x
  · exact .inr ⟨.code,plainPC a plain,h.tail plain,plainReturn false false (plainToken a.ok plain)⟩
  have align := h.special plain
  have shape := alignedShape align
  by_cases col : x = .char ':'
  · subst x
    change Shape .code (.char ':'::unpack xs) at shape
    exact .inl ⟨rfl,suf,shape.step.separators,(Statement.skip_source a.ok.tail).symm,
      .inl align,.inr (.inr ⟨_,rfl⟩)⟩
  by_cases apo : x = .char '\''
  · subst x
    exact .inl ⟨rfl,suf,shape,rfl,.inl align,.inr (.inl ⟨_,rfl⟩)⟩
  by_cases qt : x = .char '"'
  · subst x;exact .inr ⟨.quoted,rfl,Expression.Literal.span align,rfl⟩
  by_cases rem : x = .keyword .rem
  · subst x;exact .inr ⟨.remark,rfl,trivial,rfl⟩
  have dat : x = .keyword .data := by
    apply Classical.byContradiction
    intro no
    exact plain ⟨col,apo,qt,rem,no⟩
  subst x
  change Shape .code (.keyword .data::unpack xs) at shape
  exact .inr ⟨.fields,rfl,⟨Screen.dataStart (.inl align),shape.step⟩,rfl⟩

end GWBasic.Proofs.Text.Control.Stack
