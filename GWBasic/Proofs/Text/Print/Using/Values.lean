import GWBasic.Proofs.Text.Print.Using.Read
import GWBasic.Proofs.Text.Print.Using.List
import GWBasic.Proofs.Text.Print.End

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame compared compared_eq located splitGas)
open Control.Path (exec more)
open Expression (Path args rest Input)
open Kraken.AArch64 (MachineState MachineData)
open Spec.Text (Field)
open ImageIndex (opcode codeSize)
open Entry.Flow (head packed)
open Entry.Packed (Holds)
open Statement (Fragment Cursor)
open Expression.Temps (skipCost)
open Spec (Code Datum)
open Spec.Session (perform)
open Evaluation (Focus)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k width : Nat} {pc dst : Int64}
  {b : UInt8} {c : Char} {v : Spec.Value} {d e : MachineData} {q : Word} {z : Nat} {a : CPU.State}
  {fmt : Field} {pat : Pattern} {str : String} {w shadow : Spec.Workspace} {env : Runtime}
  {loc : Option Nat} {lines : List Spec.Line} {stop : Nat} {xs ys raw tail : Code} {r : Fragment}
  {P : Invariant} {pending : Spec.Pending}

/-! Both exits release the entire 64-byte format frame before resuming the ordinary PRINT and statement continuations. -/

theorem pop (h : View w env shadow r loc lines stop n xs pc s m)
    (jump : Block.atInstruction (pc+4) s = .ok (.internal,located dst s)) (gas : Nat)
    (op : opcode pc = Expression.Calls.pop 64 := by rfl)
    (code : index pc < codeSize := by decide +kernel)
    (next : addressOK codeSize (pc+4) := by decide +kernel)
    (plain : pc+4 ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ u, Focus w env shadow r loc lines stop n xs dst s u ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,stack,k,_,eb⟩ := Expression.Calls.adjust (cap:=262144) (q:=262144) h.machine h.stack
    (by decide) (by decide) (by decide) (by rw [op]; exact Expression.Calls.add h.stack 64 _) (gas+1)
    code next (by rw [op];exact nofun)
  obtain ⟨u,last,ku,eu⟩ := hb.step jump gas plain
  have f : Frame s s [] := .refl
  have all := k.trans (Expression.Calls.Preserved.upper ku)
  exact ⟨u,⟨h.ok,h.input,h.source,all.active h.active f last (stack.keep ku),h.cursor,
    last.area.count,h.capacity⟩,eb.trans eu⟩

theorem trailing (h : View w env shadow r loc lines stop n xs textpc%L.usingEnd s m)
    (done : args xs = []) (enough : 2000008 ≤ gas) :
    Matches (Related P) (Evaluation.resume loc lines (rest xs) env (env.state w pending) ())
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨u,last,eq⟩ := pop h (textstep%L.usingEnd_4 _) j
  rw [eq]
  exact after last done (by omega)

theorem newline {steps : List Nat}
    (h : View w env shadow r loc lines stop n xs textpc%L.fieldOutput_64 s m)
    (enough : 2000038 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (ending env.width raw (args xs))
      (next w env.width fmt steps loc (Evaluation.resume loc lines (rest xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨u,last,eq⟩ := pop h (textstep%L.fieldOutput_68 _) j
  rw [eq,endLine]
  apply printed last (by omega)
  intro t z l ready low
  rw [Evaluation.checkEnd]
  exact Evaluation.finishStatement ready.ok ready.input.toTail ready.input.aligned ready.source
    ready.active ready.cursor pending low

/-! A separator advances past spaces. Only the end of the source, a colon or an apostrophe suppresses the final newline. -/

section
open Entry.Test (Case Checks)
open Statement (delimiter)

private def separators : List Case := [⟨.eq,59,textpc%L.usingNext⟩,⟨.eq,44,textpc%L.usingNext⟩]

private theorem checks : Checks exec .X1 textpc%L.fieldOutput_64 textpc%L.fieldOutput_48 separators := by
  text_chain L.fieldOutput_48 to L.fieldOutput_64

theorem decideSeparator (cur : Cursor stop (packed xs) s) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.fieldOutput_48 s
      (if head xs = 59 ∨ head xs = 44 then textpc%L.usingNext else textpc%L.fieldOutput_64) t := by
  obtain ⟨t,fr,path⟩ := Path.test checks s
  have decision : ∀ b : UInt8, Entry.Test.select textpc%L.fieldOutput_64 (CPU.widen b) separators =
      if b = 59 ∨ b = 44 then textpc%L.usingNext else textpc%L.fieldOutput_64 := by decide +kernel
  rw [cur.head,decision] at path
  exact ⟨t,fr,path⟩

private def tests : List Case :=
  [⟨.eq,58,textpc%L.usingEnd⟩,⟨.ne,39,textpc%L.usingItem⟩]

private theorem endChecks : Checks exec .X1 textpc%L.usingEnd textpc%L.usingNext_8 tests := by
  text_chain L.usingNext_8 to L.usingEnd

theorem decideEnd (cur : Cursor stop (packed xs) s) (input : Input r xs) :
    ∃ t, Frame s t [] ∧ Path 5 textpc%L.usingNext_4 s
      (if args xs = [] then textpc%L.usingEnd else textpc%L.usingItem) t := by
  have empty : args xs = [] ↔ delimiter (head xs) := Control.Path.empty input.toTail.toTokens
  have test := Path.step (textstep%L.usingNext_4 s)
  simp only [show s.get .X1 = CPU.widen (head xs) from cur.head,beq_iff_eq] at test
  by_cases z : head xs = 0
  · rw [z] at test
    rw [ite_eq_left (empty.mpr (.inl z))]
    exact ⟨s,.refl,test.extend (by decide)⟩
  have nz : CPU.widen (head xs) ≠ 0 := mt (Entry.Scan.byte_eq (v:=0)).mp z
  rw [ite_eq_right nz] at test
  obtain ⟨t,fr,path⟩ := Path.test endChecks s
  have decision : ∀ b : UInt8, Entry.Test.select textpc%L.usingEnd (CPU.widen b) tests =
      if b = 39 ∨ b = 58 then textpc%L.usingEnd else textpc%L.usingItem := by decide +kernel
  rw [cur.head,decision] at path
  simp only [empty,delimiter,z,false_or]
  exact ⟨t,fr,test.add path⟩

end

/-! Use the remaining source length as a decreasing bound, including the first mandatory value and the optional final separator. -/

section
variable {steps : List Nat}

def Values (P : Invariant) (steps : List Nat) : Prop :=
  ∀ {w env shadow r loc lines stop n xs s m gas pat},
    View w env shadow r loc lines stop n xs textpc%L.usingItem s m → Resident pat n m.data →
    (args xs).length < steps.length → (pending : Spec.Pending) → cost xs + 100000 ≤ gas →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (values w env.width pat.fmt steps (args xs)) (Evaluation.resume loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m))

theorem another (ih : Values P steps)
    (h : View w env shadow r loc lines stop n (.char c::xs) textpc%L.usingNext s m)
    (res : Resident pat n m.data) (punct : Screen.punctuation c)
    (fit : (args (.char c::xs)).length ≤ steps.length)
    (enough : cost (.char c::xs) + 60000 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (separated (args xs))
      (next w env.width pat.fmt steps loc (Evaluation.resume loc lines (rest (.char c::xs)))))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨input,used,_⟩ := h.input.punct punct
  have := used.shorter
  have := paid used
  have := Evaluation.skipNext h.input.toTail
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨a,b,kb,ha,eb⟩ := h.advance input used (dst:=textpc%L.usingNext_4) (textstep%L.usingNext _) j
  obtain ⟨t,fr,path⟩ := decideEnd ha.cursor input
  obtain ⟨l,rfl⟩ := splitGas j 5
  obtain ⟨g,u,low,last,k,eq⟩ := ha.machine.walk path l
  have ready := ha.move fr last k
  rw [eb,eq,separated,←Expression.trimmed h.input.toTail.toTokens.tail,←used.next]
  by_cases done : args (Spec.spaces xs) = []
  · rw [ite_eq_left done] at ready
    rw [ite_eq_left (by rw [done];rfl)]
    have := Print.base (xs:=Spec.spaces xs)
    exact trailing ready done (by omega)
  rw [ite_eq_right done] at ready
  rw [ite_eq_right (by simpa using done)]
  exact ih ready (res.keep (kb.trans k)) (by omega) pending (by omega)

theorem continueList (ih : Values P steps)
    (h : View w env shadow r loc lines stop n xs textpc%L.fieldOutput_48 s m)
    (res : Resident pat n m.data) (fit : (args xs).length ≤ steps.length)
    (enough : cost xs + 60004 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (suffix env.width raw (args xs))
      (next w env.width pat.fmt steps loc (Evaluation.resume loc lines (rest xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨t,fr,path⟩ := decideSeparator h.cursor
  obtain ⟨j,rfl⟩ := splitGas gas 4
  obtain ⟨g,u,low,last,k,eq⟩ := h.machine.walk path j
  have ready := h.move fr last k
  rw [eq]
  by_cases sep : head xs = 59 ∨ head xs = 44
  · rw [ite_eq_left sep] at ready
    rcases sep with semi|comma
    · obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ';'::ts := Control.Path.symbol h.input.toTail.toTokens semi
      rw [(h.input.punct (by decide)).2.2]
      exact another ih ready (res.keep k) (by decide) fit (by omega)
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ','::ts := Control.Path.symbol h.input.toTail.toTokens comma
    rw [(h.input.punct (by decide)).2.2]
    exact another ih ready (res.keep k) (by decide) fit (by omega)
  rw [ite_eq_right sep] at ready
  have ok := h.input.toTail.toTokens
  have := Print.base (xs:=xs)
  unfold suffix
  split
  · rename_i ts e
    exact (sep (.inl ((ok.begins 59).mpr ⟨ts,e⟩))).elim
  · rename_i ts e
    exact (sep (.inr ((ok.begins 44).mpr ⟨ts,e⟩))).elim
  exact newline ready (by omega)

end

/-! Every numeric expression prints a field with its margins. A string raises type mismatch before writing any part of that item. -/

variable {steps : List Nat}

theorem emit (ih : Values P steps)
    (h : View w env shadow r loc lines stop n xs textpc%L.usingItem_12 s m)
    (res : Resident pat n m.data) (val : Holds s v) (fit : (args xs).length ≤ steps.length)
    (enough : cost xs + 89044 ≤ gas) :
    Matches (Related P) (number env.width pat.fmt loc
      (next w env.width pat.fmt steps loc (Evaluation.resume loc lines (rest xs)))
      raw (args xs) env (env.state w pending) v)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 4512
  obtain ⟨l,a,b,lo,fa,num,small,ha,kb,eb⟩ := renderValue h.machine val pat.fractional pat.whole h.stack
    (res.read _ _ (by simp [Pattern.slots])) (res.read _ _ (by simp [Pattern.slots])) j
  have ready := h.preserved fa ha kb
  obtain ⟨i,rfl⟩ := splitGas l 24528
  obtain ⟨g,t,u,low,last,kept,eu⟩ := printField ready (res.keep kb) num small i
  rw [eb,eu,number,row]
  exact Entry.output_match _ (Entry.output_match _ (continueList (raw:=raw) ih last kept fit (by omega)))

theorem dispatchValue {x : Datum} (ih : Values P steps)
    (h : View w env shadow r loc lines stop n xs textpc%L.usingItem_4 s m)
    (res : Resident pat n m.data) (val : Expression.Returned s m.data x)
    (fit : (args xs).length ≤ steps.length) (enough : cost xs + 99959 ≤ gas) :
    Matches (Related P) (operand env.width pat.fmt loc
      (next w env.width pat.fmt steps loc (Evaluation.resume loc lines (rest xs)))
      raw env (env.state w pending) (x,args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  let a := compared s .X15 1
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.usingItem_4 _) (j+1)
  obtain ⟨u,last,k,eq⟩ := hb.step (textstep%L.usingItem_8 a) j
  have fr : Frame s a [] := Frame.refl.cmp
  have ready := h.move fr last (kb.trans k)
  rw [eb,eq]
  cases val with
  | num held =>
    have no : ¬ a.equal = true := by
      simp only [a,compared_eq,held.width_eq]
      cases Spec.Value.kind _ <;> decide
    rw [ite_eq_right no] at ready
    exact emit (raw:=raw) ih ready (res.keep (kb.trans k)) (held.frame fr) fit (by omega)
  | str tag slot =>
    rw [ite_eq_left (show a.equal = true by simp [a,compared_eq,tag])] at ready
    have := Print.base (xs:=xs)
    exact ready.active.fail Control.Repair.correction .typeMismatch pending (by omega)

theorem valuesCorrect (steps : List Nat) : Values P steps := by
  induction steps with
  | nil =>
    intro w env shadow r loc lines stop n xs s m gas pat h res fit
    exact (Nat.not_lt_zero _ fit).elim
  | cons i steps ih =>
    intro w env shadow r loc lines stop n xs s m gas pat h res fit pending enough
    rw [step,read]
    apply readItem h res pending _ enough
    intro e ys t u count d g used ready kept val wide pay
    rw [←wide,←used.next]
    exact dispatchValue ih ready kept val (by rw [List.length_cons] at fit;have := used.shorter;omega) pay

end GWBasic.Proofs.Text.Print.Using
