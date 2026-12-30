import GWBasic.Proofs.Text.Print.Operand

/-! The two special PRINT items start with a single packed byte. Short names and longer variable names are still ordinary expressions. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Control.Path (exec more)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg}
open Expression.Temps (At)
open High (HasByte)

variable {d e : MachineData} {p q : Word} {cs ds : List Char} {c : Char} {x : String}
open Spec.Session (perform)
open Terminal (Width)
variable {cols col len : Nat} {loc : Option Nat} {k : Action.Done Unit}
open Expression (StringAt address)
open Evaluation (Focus)
open Spec (Code Datum Value)
open Statement (Fragment)
variable {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line}
  {stop : Nat} {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
open Entry.Flow (head packed size)
open Expression (args rest budget Input Success Top Consumed)
open Expression.Temps (skipCost)
open Spec (spaces)
open Spec.Session (lift)
variable {steps : List Nat} {raw tail : Code} {trailing : Bool} {v : Datum}


open Screen (mark)
open Statement (nameOf spelling)

theorem marker (a : Control.Tokens xs) (hit : head xs = b)
    (other : ∀ kw, keywordByte kw ≠ b := by intro kw; cases kw <;> decide +kernel)
    (large : 126 < b.toNat := by decide) :
    ∃ ys, xs = mark b :: ys := by
  cases xs with
  | nil => change 0 = b at hit;subst b;contradiction
  | cons t xs =>
    rw [Entry.Flow.head_cons] at hit
    refine ⟨xs,congrArg (· :: xs) ?_⟩
    cases t with
    | keyword kw => exact False.elim (other kw hit)
    | char d =>
      have code := Statement.char_code a.ok
      change d.toNat.toUInt8 = b at hit
      rw [hit] at code
      exact (congrArg Spec.Token.char code).symm
    | numeric v =>
      subst b
      cases v <;> simp [Entry.Store.tag,tokenBytes,Spec.Value.kind] at large
    | _ => subst b;contradiction

theorem reserved (h : Input r xs) (word : (Spec.identifier (args xs)).1 = x)
    (used : Spec.textKeywords.contains x = true := by decide +kernel)
    (unique : ∀ k : UInt8, nameOf k = x → k = b := by decide +kernel) : head xs = b := by
  cases xs with
  | nil => rw [←word] at used; contradiction
  | cons t xs =>
    cases t with
    | char d =>
      by_cases big : 126 < d.toNat
      · have id := (Expression.marker_name h.toTail.toTokens h.aligned big).1
        change Spec.identifier (args (.char d::xs)) = _ at id
        rw [id] at word
        exact unique _ word
      rw [←word] at used
      exact (Expression.ordinary h.aligned (by omega) used).elim
    | _ => rw [←word] at used; contradiction

theorem spcSource (h : Input r (mark 210 :: xs)) :
    Spec.identifier (args (mark 210 :: xs)) = ("SPC",args xs) ∧
    Input r (spaces xs) ∧ Consumed (mark 210 :: xs) (spaces xs) := by
  refine ⟨(Expression.marker_name h.toTail.toTokens h.aligned (by decide)).1,?_⟩
  obtain ⟨k,target,cs,ok,start⟩ := h.aligned
  have aligned := Screen.following (target:=target) (k:=k) ok [] start.symm (by decide)
  have tail : Control.Tail r xs := h.toTail.drop h.shape.step.step.step
  refine ⟨⟨tail.spaced,aligned.spaces,Entry.Flow.space_free _⟩,
    Expression.consumedChar h.toTail.toTokens ?_ rfl⟩
  change (args xs).length < (_ :: _ :: _ :: args xs).length
  simp;omega

theorem usingSource (h : Input r (mark 215 :: xs)) :
    Spec.identifier (args (mark 215 :: xs)) = ("USING",args xs) ∧
    Input r (spaces xs) ∧ Consumed (mark 215 :: xs) (spaces xs) := by
  refine ⟨(Expression.marker_name h.toTail.toTokens h.aligned (by decide)).1,?_⟩
  obtain ⟨k,target,cs,ok,start⟩ := h.aligned
  have aligned := Screen.following (target:=target) (k:=k) ok [] start.symm (by decide)
  have tail : Control.Tail r xs := h.toTail.drop h.shape.step.step.step.step.step
  refine ⟨⟨tail.spaced,aligned.spaces,Entry.Flow.space_free _⟩,
    Expression.consumedChar h.toTail.toTokens ?_ rfl⟩
  change (args xs).length < (_ :: _ :: _ :: _ :: _ :: args xs).length
  simp;omega


theorem spc (ih : ListOK P steps)
    (h : Focus w env shadow r loc lines stop n xs textpc%L.printSpaces s m)
    (hit : head xs = 210) (fit : (args xs).length ≤ steps.length + 1)
    (enough : cost xs ≤ gas+400) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (content w env.width (args xs))
      (next w env.width steps loc (Evaluation.resume loc lines (rest xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨ts,rfl⟩ := marker h.input.toTail.toTokens hit
  obtain ⟨id,input,used⟩ := spcSource h.input
  have := Evaluation.skipNext h.input.toTail
  have := paid used
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost ts)
  obtain ⟨t,u,_,last,eq⟩ := h.advance input used (dst:=textpc%L.printSpaces_4)
    (textstep%L.printSpaces _) j
  rw [eq,spacing id,←Expression.trimmed h.input.toTail.toTokens.tail,←used.next]
  exact leftParen ih last (by have := used.shorter;omega) (by omega)

end GWBasic.Proofs.Text.Print
