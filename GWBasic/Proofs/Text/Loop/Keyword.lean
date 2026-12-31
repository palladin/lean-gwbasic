import GWBasic.Proofs.Text.Loop.Operand
import GWBasic.Proofs.Text.Conditional.Choose

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Tokens)
open Entry (Frame located splitGas)
open Entry.Flow (head size)
open Entry.Flow.Loop (At span)
open Entry.Flow.Stack (base)
open Entry.Flow.Assignment (name)
open Entry.Packed (Holds)
open Entry.Scan.Extended.Conversion (stepSite)
open Statement (Fragment delimiter)
open Expression (args rest budget Caller)
open Expression.Temps (skipCost)
open Evaluation (Focus)
open Spec (Code spaces Value NumericType)
open Spec.Session (perform)
open Kraken.AArch64 (MachineState)

variable {w shadow : Spec.Workspace} {env e : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n depth : Nat} {pc dst : Int64} {r : Fragment}
  {xs ys raw : Code} {i : Fin 26} {kind : NumericType} {P : Invariant} {pending : Spec.Pending}
  {start bound stride v : Value}

/-! The last operand must end at a statement boundary before the counter or any stack entry is committed. -/

section
structure Limits (s : CPU.State) (depth : Nat) (kind : NumericType) (start bound : Value) : Prop where
  narrow : kind ≠ .double
  space : depth < Spec.frameLimit
  first : At s 880 start
  limit : At s (base depth+8) bound
  initialKind : start.kind = kind
  limitKind : bound.kind = kind

theorem Limits.same (h : Limits s depth kind start bound) (mem : t.mem = s.mem) :
    Limits t depth kind start bound :=
  {h with first := h.first.same mem, limit := h.limit.same mem}

private def tests : List Entry.Test.Case :=
  [⟨.eq,0,textpc%L.saveStride⟩,⟨.eq,39,textpc%L.saveStride⟩,⟨.ne,58,textpc%L.syntax⟩]

open Control.Path (more) in
private theorem checks : Entry.Test.Checks Control.Path.exec .X1 textpc%L.saveStride textpc%L.checkStride tests := by
  text_chain L.checkStride to L.saveStride

private theorem branch : ∀ b : UInt8, Entry.Test.select textpc%L.saveStride (CPU.widen b) tests =
    if delimiter b then textpc%L.saveStride else textpc%L.syntax := by decide +kernel

theorem endHeader (h : Focus w env shadow r loc lines stop n xs textpc%L.checkStride s m)
    (saved : Limits s env.stack.length kind start bound) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (val : Holds s stride) (typed : stride.kind = kind) (pending : Spec.Pending) (enough : 6400142 ≤ gas) :
    Matches (Related P) (afterStep ⟨loc,rest xs,lines⟩ (name i kind) start bound (args xs)
      env (env.state w pending) stride) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,t,u,low,fr,cur,last,eq⟩ :=
    Control.Path.test checks h.active h.cursor (gas:=gas) (need:=6400136) enough
  rw [branch] at last
  rw [eq,afterStep]
  have empty : args xs = [] ↔ delimiter (head xs) := Control.Path.empty h.input.toTail.toTokens
  by_cases done : delimiter (head xs)
  · rw [ite_eq_left done] at last
    rw [ite_eq_left (empty.mpr done)]
    exact saveStride last (h.source.keep fr) (h.input.toTail.finish h.input.aligned done)
      cur saved.narrow (saved.first.same fr.mem) (saved.limit.same fr.mem)
      saved.initialKind saved.limitKind typed ((fr.reg _ (by decide)).trans dest) (val.frame fr) saved.space pending low
  rw [ite_eq_right done] at last
  rw [ite_eq_right (mt empty.mp done)]
  exact last.syntaxError Control.Repair.correction pending (by omega)

theorem stepOperand (h : Focus w env shadow r loc lines stop n xs textpc%L.strideValue s m)
    (saved : Limits s env.stack.length kind start bound) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (val : Holds s v) (pending : Spec.Pending) (enough : 6400554 ≤ gas) :
    Matches (Related P) (stepValue ⟨loc,rest xs,lines⟩ (name i kind) start bound
      env (env.state w pending) (.num v,args xs)) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 9
  obtain ⟨g,t,u,low,fr,last,target,eq⟩ :=
    widthOf h dest (dst:=textpc%L.strideValue_4) (textstep%L.strideValue _) j
  rw [eq]
  apply coerce stepSite last (val.frame fr) target pending
    (afterStep ⟨loc,rest xs,lines⟩ (name i kind) start bound (args xs)) (need:=6400142) (by omega) (by decide)
  intro e a b stride count ready stack mem reg held typed left
  exact endHeader ready (stack.symm ▸ saved.same (mem.trans fr.mem))
    (reg.trans ((fr.reg _ (by decide)).trans dest)) held typed pending left

end

/-! The expression evaluator may allocate variables and strings. It preserves the loop fields and the frame count in low memory. -/

private theorem depthOf {x y : Nat} (a : x ≤ Spec.frameLimit) (b : y ≤ Spec.frameLimit)
    (h : Entry.Flow.Stack.count x = Entry.Flow.Stack.count y) : y = x := by
  have eq := congrArg UInt8.toNat h
  change 24*x%256 = 24*y%256 at eq
  unfold Spec.frameLimit at a b
  omega

theorem depthEq (a : Active w env shadow loc lines pc s m)
    (b : Active w e shadow loc lines dst t u) (keep : Caller.Keep s t) :
    e.stack.length = env.stack.length := by
  have buf := keep.bytes a.frames.size (by decide) (by simp)
  exact depthOf a.frames.fits b.frames.fits ((bytesAt.cons.mp buf).1.symm.trans (bytesAt.cons.mp b.frames.size).1)

theorem keepStart (keep : Caller.Keep s t) (first : At s 880 start) : At t 880 start :=
  keep.bytes first (by decide) (by rw [span];have := Entry.Packed.size_le start.kind;omega)

theorem Limits.retained (h : Limits s depth kind start bound) (keep : Caller.Keep s t) :
    Limits t depth kind start bound := by
  have := Entry.Flow.Loop.room h.space
  refine {h with first := keepStart keep h.first, limit := keep.bytes h.limit ?_ ?_}
  · unfold base;omega
  · rw [span];have := Entry.Packed.size_le bound.kind;omega

theorem readStep (h : Focus w env shadow r loc lines stop n xs textpc%L.forStep_4 s m)
    (saved : Limits s env.stack.length kind start bound) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (trim : spaces raw = args xs) (pending : Spec.Pending) (enough : budget {} xs+4080000+67 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w raw)
      (stepValue ⟨loc,rest xs,lines⟩ (name i kind) start bound))
      (Console.cycle .terminal gas (.running none m)) := by
  apply Evaluation.atomWithCredit 4080000 h pending _ trim (dst:=textpc%L.forStep_8) (textstep%L.forStep_4 _) enough
  intro e ys t u count d g used top result pay
  have ready := Evaluation.focus top
  have low := (top.saved.history _ _ rfl).2.low (h.machine.rep.state.data.pc s.pc)
  have depth := depthEq h.active ready.active low
  have pos := (top.saved.reg _ rfl).trans dest
  change 2328135+4080000+500000*(args ys).length+5*size ys ≤ g+41 at pay
  obtain ⟨j,rfl⟩ := splitGas g 2
  obtain ⟨a,b,fr,last,eq⟩ := operand ready result.result (next:=textpc%L.strideValue)
    (textstep%L.forStep_8 _) (fun a => textstep%L.forStep_12 a) j
  rw [eq,←used.next]
  cases result.result with
  | str tag slot => exact last.active.fail Control.Repair.correction .typeMismatch pending (by omega)
  | num held =>
    exact stepOperand last (by rw [depth];exact (saved.retained low).same fr.mem)
      ((fr.reg _ (by decide)).trans pos) (held.frame fr) pending (by omega)

/-! TO and STEP are single bytes. Once the keyword is consumed, both readers skip exactly the leading spaces of the next operand. -/

open Record (unpack expandByte)
open Entry.Store.Extended (tag)
open Entry.Flow (splitArgs)

variable {key : Spec.Keyword}

theorem keywordHead (a : Tokens xs) (key : Spec.Keyword)
    (test : ∀ c : UInt8, tag ((expandByte (Char.ofNat c.toNat)).headD (.char ' ')) =
      keywordByte key ↔ c = keywordByte key := by decide +kernel) :
    (∃ ts, args xs = .keyword key :: ts) ↔ head xs = keywordByte key := by
  constructor
  · rintro ⟨ys,eq⟩
    apply (a.symbol _ test).mp
    unfold args at eq
    generalize unpack xs = us at eq ⊢
    cases us with
    | nil => contradiction
    | cons y ys =>
      rw [splitArgs,Spec.Parser.splitStatement.split] at eq
      split at eq
      · contradiction
      split at eq
      · contradiction
      dsimp only at eq
      rw [(List.cons.inj eq).1];rfl
  · intro test
    obtain ⟨xs,rfl⟩ := (Conditional.leadingKey a).mp test
    exact ⟨args xs,rfl⟩

theorem consumedKey (a : Tokens (.keyword key :: xs)) :
    Expression.Consumed (.keyword key :: xs) (spaces xs) := by
  have le : (spaces (args xs)).length ≤ (args xs).length := (List.dropWhile_suffix _).length_le
  have bytes := a.tail.length
  refine ⟨?_,?_,Expression.sameRest a.tail,(Expression.Taken.one (by rfl)).spaced⟩
  · rw [Expression.trimmed a.tail]
    exact Nat.lt_succ_of_le le
  · change size (spaces xs) < size xs + 1
    omega

theorem nextKey (h : Focus w env shadow r loc lines stop n (.keyword key::xs) pc s m)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar (s.put .X30 dst.toUInt64.toBitVec)))
    (gas : Nat) (rem : key ≠ .rem := by decide) (dat : key ≠ .data := by decide)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Frame s t Control.Path.nextRegs ∧ Focus w env shadow r loc lines stop n (spaces xs) dst t u ∧
      Console.cycle .terminal (gas+skipCost xs) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have a := h.input.toTail.toTokens
  have input := Conditional.afterKey h.input.suffix a rem dat
  obtain ⟨t,u,fr,last,cur,kept,eq⟩ := h.machine.next a.tail (b:=keywordByte key) h.cursor bl gas plain
  exact ⟨t,u,fr,⟨h.ok,input,h.source.keep fr,(Expression.Temps.Kept.upper (n:=n) kept).active fr h.active last,
    cur,last.area.count,by have := h.capacity;have := (consumedKey a).shorter;omega⟩,eq⟩

end GWBasic.Proofs.Text.Loop
