import GWBasic.Proofs.Text.Frames.ScanSource

/-! Quotes, REM and DATA choose different rules for the same separator bytes. -/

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
open Expression.Literal (Span text quote ending)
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
