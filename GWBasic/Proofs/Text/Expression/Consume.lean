import GWBasic.Proofs.Text.Expression.KeySpec
import GWBasic.Proofs.Text.Expression.Punctuation
import GWBasic.Proofs.Text.Expression.Call

/-! Accounting for the two views of a consumed expression token.
Source length pays for recursive descent. Packed length accounts
for cursor movement through the actual byte stream. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}

/-- The expanded characters consumed at the front of the argument must
be exactly those consumed at the front of the line. IF retains the rest
of the line, including separators and both arms. -/
def Taken (xs ys : Code) :=
  ∃ pre, unpack xs = pre ++ unpack ys ∧ args xs = pre ++ args ys

theorem Taken.refl : Taken xs xs := ⟨[],rfl,rfl⟩

theorem Taken.trans {zs : Code} (h : Taken xs ys) (k : Taken ys zs) : Taken xs zs := by
  obtain ⟨as,a,b⟩ := h
  obtain ⟨bs,c,d⟩ := k
  exact ⟨as++bs,by rw [a,c,List.append_assoc],by rw [b,d,List.append_assoc]⟩

theorem Taken.one {t : Token} (eq : args (t::xs) = Record.unpackToken t ++ args xs) :
    Taken (t::xs) xs := ⟨_,rfl,eq⟩

theorem Taken.trim (xs : Code) : Taken xs (spaces xs) := by
  induction xs with
  | nil => exact .refl
  | cons t xs ih =>
    rw [spaces,List.dropWhile_cons]
    split
    · rename_i h
      rw [beq_iff_eq.mp h]
      exact (Taken.one (by rfl)).trans ih
    · exact .refl

theorem Taken.spaced (h : Taken xs ys) : Taken xs (spaces ys) := h.trans (.trim _)

theorem Taken.text {cs : List Char} (small : ∀ c ∈ cs, c.toNat ≤ 126)
    (raw : xs = cs.map Token.char ++ ys) (front : args xs = cs.map Token.char ++ args ys) : Taken xs ys := by
  refine ⟨cs.map Token.char,?_,front⟩
  rw [raw]
  suffices unpack (cs.map Token.char) = cs.map Token.char by
    rw [unpack,List.flatMap_append]
    exact congrArg (· ++ unpack ys) this
  clear raw front
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons]
    change Record.expandByte c ++ unpack (cs.map Token.char) = _
    rw [Record.expandByte,ite_eq_left (small c (by simp)),ih (fun d m => small d (by simp [m]))]
    rfl

theorem Taken.drop (h : Taken xs ys) :
    (unpack xs).drop ((args xs).length - (args ys).length) = unpack ys := by
  obtain ⟨pre,src,part⟩ := h
  rw [src,part,List.length_append,Nat.add_sub_cancel,List.drop_left]

structure Consumed (xs ys : Code) : Prop where
  shorter : (args ys).length < (args xs).length
  bytes : size ys < size xs
  next : rest ys = rest xs
  taken : Taken xs ys

theorem Consumed.trans {zs : Code} (h : Consumed xs ys) (k : Consumed ys zs) :
    Consumed xs zs :=
  ⟨Nat.lt_trans k.shorter h.shorter,Nat.lt_trans k.bytes h.bytes,k.next.trans h.next,h.taken.trans k.taken⟩

theorem trimmed (h : Tokens xs) : args (spaces xs) = spaces (args xs) := by
  rw [args,←h.source,split_spaces]

theorem sameRest (h : Tokens xs) : rest (spaces xs) = rest xs := by
  rw [rest,←h.source,split_spaces]

theorem consumedChar (h : Tokens (.char c :: xs))
    (shorter : (args xs).length < (args (.char c :: xs)).length)
    (next : rest xs = rest (.char c :: xs))
    (word : args (.char c :: xs) = Record.unpackToken (.char c) ++ args xs := by rfl) :
    Consumed (.char c :: xs) (spaces xs) := by
  have le : (spaces (args xs)).length ≤ (args xs).length := (List.dropWhile_suffix _).length_le
  have bytes := h.tail.length
  refine ⟨by rw [trimmed h.tail];omega,?_,(sameRest h.tail).trans next,(Taken.one word).spaced⟩
  change size (spaces xs) < size xs + 1
  omega

theorem Input.punct (h : Input r (.char c :: xs)) (test : Screen.punctuation c) :
    Input r (spaces xs) ∧ Consumed (.char c :: xs) (spaces xs) ∧
    args (.char c :: xs) = .char c :: args xs := by
  have all : ∀ a ∈ "+-*/\\^=<>(),;$%#!".toList,
      a.toNat ≤ 126 ∧ a ≠ ':' ∧ a ≠ '\'' ∧ a ≠ '"' := by decide +kernel
  obtain ⟨small,col,com,qt⟩ := all c (List.contains_iff_mem.mp test)
  have one : unpack (.char c :: xs) = .char c :: unpack xs := by
    simp [unpack,Record.unpackToken,Record.expandByte,small]
  have shape := h.shape
  rw [one] at shape
  have tail := shape.step
  simp [Interactive.Entry.Flow.Lexical.stepMode,qt,com] at tail
  have split := split_cons (x := .char c) (unpack xs) (by simpa) (by simpa) (by simpa)
  have eq : args (.char c :: xs) = .char c :: args xs := by rw [args,one,split]
  exact ⟨⟨(h.toTail.drop tail).spaced,(h.aligned.punct test).spaces,space_free _⟩,
    consumedChar h.toTail.toTokens (by rw [eq,List.length_cons];omega) (by rw [rest,rest,one,split])
      (by rw [eq];simp [Record.unpackToken,Record.expandByte,small]),eq⟩

theorem Input.afterKey (h : Input r (key :: xs)) :
    Input r (spaces xs) ∧ Consumed (key :: xs) (spaces xs) := by
  obtain ⟨k,target,cs,ok,start⟩ := h.aligned
  have aligned := Screen.following (target := target) (k := k) ok [] start.symm
    (by decide : 126 < (Char.ofNat 209).toNat)
  have shape : Shape .code (Statement.spelling "INKEY" ++ unpack xs) := h.shape
  have tail : Tail r xs := h.toTail.drop shape.step.step.step.step.step
  have eq : args (key :: xs) = Statement.spelling "INKEY" ++ args xs := rfl
  refine ⟨⟨tail.spaced,aligned.spaces,space_free _⟩,consumedChar h.toTail.toTokens ?_ rfl⟩
  rw [eq,List.length_append,show (Statement.spelling "INKEY").length = 5 from rfl];omega


end GWBasic.Proofs.Text.Expression
