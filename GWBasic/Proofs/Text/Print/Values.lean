import GWBasic.Proofs.Text.Print.Count

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame compared compared_eq splitGas)
open Kraken.AArch64 (MachineState MachineData)
open Spec.Session (perform)
open Terminal (Width)
open Evaluation (Focus)
open Spec (Code Datum Value spaces)
open Statement (Fragment)
open Entry.Flow (head packed)
open Expression (args rest Input Consumed)
open Expression.Temps (skipCost)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {dst : Int64} {b : UInt8}
  {d e : MachineData} {cs : List Char} {c : Char} {x : String} {loc : Option Nat}
  {k : Action.Done Unit} {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line}
  {stop : Nat} {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {steps : List Nat} {raw tail : Code} {v : Datum}

/-! Check the right delimiter before converting the SPC operand, even when the operand has the wrong type or overflows a byte. -/

theorem operand (ih : ListOK P steps)
    (h : Focus w env shadow r loc lines stop n xs textpc%L.printSpaces_16 s m)
    (trim : spaces raw = args xs) (fit : (args xs).length ≤ steps.length + 1)
    (enough : cost xs ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w raw)
      (countSpaces w env.width steps loc (Evaluation.resume loc lines (rest xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  apply readItem h trim pending _ (dst:=textpc%L.printSpaces_20) (textstep%L.printSpaces_16 _)
    (by omega)
  intro e ys t u count d g used top result wide pay
  have := base (xs:=ys)
  have := used.shorter
  obtain ⟨j,rfl⟩ := splitGas g 2
  obtain ⟨a,b,fr,kept,after,eq⟩ := Expression.Calls.check top 41 textpc%L.printSpaces_28
    (textstep%L.printSpaces_20 _) (fun a => textstep%L.printSpaces_24 a) j
  rw [eq,←wide,←used.next]
  dsimp only [countSpaces]
  by_cases yes : head ys = 41
  · rw [ite_eq_left yes] at after
    obtain ⟨ts,rfl⟩ : ∃ ts, ys = .char ')' :: ts := Control.Path.symbol top.input.toTail.toTokens yes
    obtain ⟨_,_,hi⟩ := top.input.punct (by decide)
    rw [hi]
    apply Expression.Coercion.byteCall Control.Repair.correction pending _ after
      (result.result.keep fr kept) (next:=textpc%L.printSpaces_32)
      (textstep%L.printSpaces_28 _) (need:=cost (.char ')'::ts)) (by omega) (by omega)
    intro z c i gas ready val lim low
    exact pad ih (Evaluation.focus ready) (by omega) val lim low
  rw [ite_eq_right yes] at after
  have no : ¬∃ ts, args ys = .char ')' :: ts := mt (top.input.toTail.toTokens.begins 41).mpr yes
  split
  · rename_i ts eq;exact (no ⟨ts,eq⟩).elim
  exact after.active.syntaxError Control.Repair.correction pending (by omega)

theorem leftParen (ih : ListOK P steps)
    (h : Focus w env shadow r loc lines stop n xs textpc%L.printSpaces_4 s m)
    (fit : (args xs).length ≤ steps.length + 1) (enough : cost xs ≤ gas) :
    Matches (Related P) (spacesCall w env.width steps loc
      (Evaluation.resume loc lines (rest xs)) env pending (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  have := base (xs:=xs)
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,_,last,eq⟩ := h.require 40 textpc%L.printSpaces_12
    (textstep%L.printSpaces_4 _) (fun a => textstep%L.printSpaces_8 a) j
  rw [eq]
  unfold spacesCall
  by_cases yes : head xs = 40
  · rw [ite_eq_left yes] at last
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char '(' :: ts := Control.Path.symbol h.input.toTail.toTokens yes
    obtain ⟨input,used,hi⟩ := h.input.punct (by decide)
    have := Evaluation.skipNext h.input.toTail
    have := paid used
    obtain ⟨g,rfl⟩ := splitGas j (skipCost ts)
    obtain ⟨a,b,_,ready,run⟩ := last.advance input used (dst:=textpc%L.printSpaces_16)
      (textstep%L.printSpaces_12 _) g
    rw [hi,run,←used.next]
    exact operand ih ready (Expression.trimmed h.input.toTail.toTokens.tail).symm
      (by have := used.shorter;omega) (by omega)
  rw [ite_eq_right yes] at last
  have no : ¬∃ ts, args xs = .char '(' :: ts := mt (h.input.toTail.toTokens.begins 40).mpr yes
  split
  · rename_i ts eq;exact (no ⟨ts,eq⟩).elim
  exact last.active.syntaxError Control.Repair.correction pending (by omega)

/-! The two special PRINT items start with a single packed byte. Short names and longer variable names are still ordinary expressions. -/

section
open Screen (mark)
open Statement (nameOf)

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

end

/-! The value tag selects string or numeric output. Both return to the same item boundary with the new cursor column. -/

verify_text L.item .. L.item_64

def Numbers : Prop :=
  ∀ {w env shadow r loc lines stop n xs s m v},
    (h : Focus w env shadow r loc lines stop n xs textpc%L.item_48 s m) →
    Entry.Packed.Holds s v → ∀ gas : Nat,
    ∃ g t u, gas ≤ g ∧ Focus w
      (moved env env.width v.text.length (Width.range (Terminal.widthOf h.active.saved.persistent)))
      shadow r loc lines stop n xs textpc%L.itemEnd t u ∧
      Console.cycle .terminal (gas+8203) (.running none m) = output (beforeRow env.width env.column v.text.length)
        (output (rendered v.text.toList) (Console.cycle .terminal g (.running none u)))

theorem display (numbers : Numbers)
    (h : Focus w env shadow r loc lines stop n xs textpc%L.item_40 s m)
    (val : Expression.Returned s m.data v) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Focus w
      (moved env env.width (textOf v).length (Width.range (Terminal.widthOf h.active.saved.persistent)))
      shadow r loc lines stop n xs textpc%L.itemEnd t u ∧
      Console.cycle .terminal (gas+8205) (.running none m) = output (beforeRow env.width env.column (textOf v).length)
        (output (rendered (textOf v).toList) (Console.cycle .terminal g (.running none u))) := by
  let a := compared s .X15 1
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.item_40 _) (gas+8204)
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.item_44 a) (gas+8203)
  have f : Frame s a [] := Frame.refl.cmp
  have ready := h.move f hd (kb.trans kd)
  rw [eb,ed]
  cases val with
  | num held =>
    have no : ¬ a.equal = true := by
      simp only [a,compared_eq,held.width_eq]
      cases Spec.Value.kind _ <;> decide
    rw [ite_eq_right no] at ready
    exact numbers ready (held.frame f) gas
  | str tag slot =>
    rw [ite_eq_left (show a.equal = true by simp [a,compared_eq,tag])] at ready
    exact printText ready ((f.reg _ (by decide)).trans tag)
      (by rw [f.reg _ (by decide)];exact slot.keep (kb.trans kd)) gas

theorem readValue (numbers : Numbers) (ih : ListOK P steps)
    (h : Focus w env shadow r loc lines stop n xs textpc%L.item_36 s m)
    (fit : (args xs).length ≤ steps.length + 1) (enough : cost xs ≤ gas+400) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w (args xs))
      (value w env.width steps loc (Evaluation.resume loc lines (rest xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  apply readItem h h.input.spaces pending _ (dst:=textpc%L.item_40) (textstep%L.item_36 _) enough
  intro e ys t u count d g used top result wide pay
  obtain ⟨j,rfl⟩ := splitGas g 8205
  obtain ⟨l,a,b,low,done,eq⟩ := display numbers (Evaluation.focus top) result.result j
  rw [eq,←wide,←used.next,value,row]
  exact Entry.output_match _ (Entry.output_match _ (ih false done (by have := used.shorter;omega)
    pending (by omega)))

end GWBasic.Proofs.Text.Print
