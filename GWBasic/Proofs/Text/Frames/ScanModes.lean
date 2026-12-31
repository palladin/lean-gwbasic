import GWBasic.Proofs.Text.Frames.Loose
import GWBasic.Proofs.Text.Frames.SubDecode
import GWBasic.Proofs.Text.Expression.Quotes
import GWBasic.Proofs.Text.Statement.Data

namespace GWBasic.Proofs.Text.Control.Stack

open Core AArch64 Interactive
open Interactive.Entry (encoded)
open Interactive.Entry.Flow (head mode head_cons Shape ContextMode)
open Statement (Fragment body Rest)
open Record (unpack)
open Spec (Code Token)
open Kraken.AArch64 (MachineState)
open Control.Path (more)
open Interactive.Entry.Store.Extended (CodeOK tag tag_ok)
open Spec.Parser (returnPoint)

variable {t : CPU.State} {m u : MachineState} {xs ys : Code} {a : Nat} {b : UInt8} {r : Fragment}
  {v : CPU.State} {x : Token} {q : ContextMode} {c : Char}

/-! State the source suffix for each scan mode and justify passing over ordinary text and expanded keywords. -/

section
open Expression.Literal (Span text)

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

end

/-! Quotes, REM and DATA choose different rules for the same separator bytes. -/

open Expression.Literal (text quote)
open Interactive.Entry.Flow.Lexical (field)

theorem quotedStep (a : Tokens (x::xs)) (h : Track .quoted (x::xs)) :
    Transition r .quoted x xs := by
  obtain ⟨cs,closed,after,span,eq⟩ := h
  cases cs with
  | nil =>
    cases closed with
    | false =>
      rw [span.final rfl] at eq
      contradiction
    | true =>
      change x::xs = quote::after at eq
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact .inr ⟨.code,rfl,Loose.start span.aligned,rfl⟩
  | cons c cs =>
    change x::xs = .char c :: text cs closed after at eq
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    have ne := span.inside c (by simp)
    have tag : c.toNat.toUInt8 ≠ 34 := fun h =>
      ne ((Statement.char_code a.ok).symm.trans (by rw [h];rfl))
    have nz : c.toNat.toUInt8 ≠ 0 := (tag_ok a.ok).1
    refine .inr ⟨.quoted,?_,⟨cs,closed,after,span.tail,rfl⟩,?_⟩
    · change nextPC .quoted c.toNat.toUInt8 = _
      simp [nextPC,tag,nz]
    · change returnPoint false true (Record.expandByte c ++ _) = _
      rw [Record.expandByte,ite_eq_left (span.printable _ (by simp)).2,List.singleton_append]
      simp [returnPoint,ne,resumeAt]
      rfl

theorem fieldReturn (d : Bool) (a : CodeOK (.char c::xs)) (more : ¬ (d = false ∧ c = ':')) :
    returnPoint true d (unpack (.char c::xs)) =
      returnPoint true (if c = '"' then !d else d) (unpack xs) := by
  change returnPoint _ _ (Record.expandByte c ++ _) = _
  by_cases small : c.toNat ≤ 126
  · rw [Record.expandByte,ite_eq_left small,List.singleton_append]
    cases d <;> by_cases qt : c = '"' <;> simp_all [returnPoint] <;> rfl
  have no : c ≠ '"' := fun e => by subst c;contradiction
  have plain : Plain (.char c) := by
    refine ⟨?_,?_,?_,nofun,nofun⟩ <;> intro eq <;> cases eq <;> contradiction
  rw [ite_eq_right no]
  exact plainReturn true d (plainToken a plain)

theorem fieldStep (d : Bool) (a : Tokens (x::xs)) (suf : List.IsSuffix (x::xs) r.encoded.body)
    (fields : Screen.Fields d (x::xs)) (shape : Shape (field d) (unpack (x::xs))) :
    Transition r (field d) x xs := by
  obtain ⟨c,rfl⟩ := Statement.Data.literal d shape
  rw [Screen.Fields] at fields
  split at fields
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨next,inv⟩ := Statement.Data.colon shape a.ok.tail
    exact .inl ⟨rfl,suf,next,inv,.inl fields,.inr (.inr ⟨_,rfl⟩)⟩
  · rename_i more
    have next := (Statement.Data.decode d a.ok shape more).1
    have test : ∀ b : UInt8, b ≠ 0 → ¬ (d = false ∧ Char.ofNat b.toNat = ':') →
        nextPC (field d) b = skipPC (field (if Char.ofNat b.toNat = '"' then !d else d)) := by
      cases d <;> decide +kernel
    specialize test c.toNat.toUInt8 (tag_ok a.ok).1
    rw [Statement.char_code a.ok] at test
    refine .inr ⟨field (if c = '"' then !d else d),test more,?_,?_⟩
    · generalize (if c = '"' then !d else d) = k at fields next ⊢
      cases k <;> exact ⟨fields,next⟩
    · have eq := fieldReturn d a.ok more
      generalize (if c = '"' then !d else d) = k at eq ⊢
      cases d <;> cases k <;> exact eq

theorem transition (a : Tokens (x::xs)) (suf : List.IsSuffix (x::xs) r.encoded.body)
    (h : Track q (x::xs)) : Transition r q x xs := by
  cases q with
  | code => exact codeStep a suf h
  | fields => exact fieldStep false a suf h.1 h.2
  | fieldString => exact fieldStep true a suf h.1 h.2
  | quoted => exact quotedStep a h
  | remark =>
    refine .inr ⟨.remark,?_,trivial,rfl⟩
    have nz := (tag_ok a.ok).1
    rw [head_cons]
    change nextPC .remark (tag x) = _
    rw [nextPC,ite_eq_right nz]

end GWBasic.Proofs.Text.Control.Stack
