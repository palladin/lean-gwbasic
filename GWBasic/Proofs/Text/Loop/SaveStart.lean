import GWBasic.Proofs.Text.Loop.Keyword

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Entry (Frame get_put splitGas)
open Entry.Flow (head size)
open Entry.Flow.Loop (At span narrowBytes)
open Entry.Flow.Stack (base)
open Entry.Flow.Assignment (name)
open Entry.Packed (Holds)
open Entry.Scan.Extended.Conversion (limitSite)
open Statement (Fragment delimiter)
open Expression (args rest budget)
open Expression.Temps (skipCost)
open Evaluation (Focus)
open Spec (Code spaces Value NumericType)
open Spec.Session (perform)
open Kraken.AArch64 (MachineState)

variable {w shadow : Spec.Workspace} {env e : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n depth : Nat} {pc dst : Int64} {r : Fragment}
  {xs ys raw : Code} {i : Fin 26} {kind : NumericType} {P : Invariant} {pending : Spec.Pending}
  {start bound stride v : Value}

/-! With no STEP the machine still runs the ordinary conversion and delimiter checks on the integer 1. -/

private theorem noStep (p : Spec.Cursor) (ok : depth < Spec.frameLimit) (narrow : kind ≠ .double)
    (no : ¬∃ ts, xs = .keyword .stride :: ts) :
    afterLimit w p (name i kind) depth start xs env (env.state w pending) bound =
      stepValue p (name i kind) start bound env (env.state w pending) (.int 1,xs) := by
  cases xs with
  | nil => rw [afterLimit,ite_eq_left ok]
  | cons x xs =>
    rw [afterLimit,ite_eq_left ok]
    · cases kind with
      | double => contradiction
      | integer | single => rfl
    · simp
    · exact fun ts eq => no ⟨ts,eq⟩

theorem defaultStep (h : Focus w env shadow r loc lines stop n xs textpc%L.saveLimit_20 s m)
    (saved : Limits s env.stack.length kind start bound) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (no : head xs ≠ keywordByte .stride) (pending : Spec.Pending) (enough : 6400559 ≤ gas) :
    Matches (Related P) (afterLimit w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length start (args xs)
      env (env.state w pending) bound) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 5
  let t := (((s.put .X15 2).put .X14 0).put .X23 0).put .X17 1
  have fr : Frame s t [.X15,.X14,.X23,.X17] := by unfold t; keep_registers
  have one : Holds t (.integer 1) := by
    refine ⟨?_,?_,?_⟩ <;> simp only [t,get_put,ite_true,reduceCtorEq,ite_false] <;> rfl
  have path : Expression.Path 5 textpc%L.saveLimit_20 s textpc%L.strideValue t :=
    steps% L.saveLimit_20 .. L.saveLimit_36 from s
  obtain ⟨g,u,low,last,kept,eq⟩ := h.machine.walk path j
  rw [eq,noStep _ saved.space saved.narrow (mt (keywordHead h.input.toTail.toTokens .stride).mp no)]
  exact stepOperand (h.move fr last kept) (saved.same fr.mem) ((fr.reg _ (by decide)).trans dest) one pending (by omega)

theorem selectStep (h : Focus w env shadow r loc lines stop n xs textpc%L.saveLimit_12 s m)
    (saved : Limits s env.stack.length kind start bound) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (pending : Spec.Pending) (enough : budget {} xs+4087000 ≤ gas) :
    Matches (Related P) (afterLimit w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length start (args xs)
      env (env.state w pending) bound) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨a,b,fr,last,run⟩ := h.test (keywordByte .stride) textpc%L.forStep textpc%L.saveLimit_20
    (textstep%L.saveLimit_12 _) (fun a => textstep%L.saveLimit_16 a) j
  have pos := (fr.reg .X2 (by decide)).trans dest
  rw [run]
  by_cases step : head xs = keywordByte .stride
  case neg =>
    rw [ite_eq_right step] at last
    exact defaultStep last (saved.same fr.mem) pos step pending (by simp only [budget] at enough;omega)
  rw [ite_eq_left step] at last
  obtain ⟨ys,rfl⟩ := (Conditional.leadingKey h.input.toTail.toTokens).mp step
  have use := consumedKey h.input.toTail.toTokens
  have short := use.shorter
  have bytes := use.bytes
  have cost := Evaluation.skipNext h.input.toTail
  obtain ⟨g,rfl⟩ := splitGas j (skipCost ys)
  obtain ⟨t,u,f,ready,eq⟩ := nextKey last (dst:=textpc%L.forStep_4) (textstep%L.forStep _) g
  rw [eq,show args (.keyword .stride :: ys) = .keyword .stride :: args ys from rfl,
    afterLimit,ite_eq_left saved.space,←use.next]
  exact readStep ready (saved.same (f.mem.trans fr.mem)) ((f.reg _ (by decide)).trans pos)
    (Expression.trimmed h.input.toTail.toTokens.tail).symm pending (by simp only [budget] at enough ⊢;omega)

/-! The stack limit is checked after converting the limit and before reading STEP. The bound goes into the reserved frame. -/

theorem saveLimit (h : Focus w env shadow r loc lines stop n xs textpc%L.saveLimit s m)
    (narrow : kind ≠ .double) (first : At s 880 start) (x : start.kind = kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s bound) (y : bound.kind = kind)
    (pending : Spec.Pending) (enough : budget {} xs+4088000 ≤ gas) :
    Matches (Related P) (afterLimit w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length start (args xs)
      env (env.state w pending) bound) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 8
  obtain ⟨g,a,b,left,fr,ha,ptr,upper,run⟩ := Control.Stack.available h.active
    (dst:=textpc%L.saveLimit_4) (textstep%L.saveLimit _) j
  rw [run]
  by_cases space : env.stack.length < Spec.frameLimit
  case neg =>
    rw [ite_eq_left (Nat.le_of_not_gt space)] at ha
    unfold afterLimit
    rw [ite_eq_right space]
    exact ha.fail Control.Repair.correction .memory pending (by omega)
  rw [ite_eq_right (Nat.not_le.mpr space)] at ha
  have fit := Entry.Flow.Loop.room space
  have small := narrowBytes narrow
  have pos : a.get .X8+8 = .ofNat 64 (base env.stack.length+8) := by
    rw [ptr space,BitVec.ofNat_add];rfl
  obtain ⟨k,rfl⟩ := splitGas g 82
  obtain ⟨l,t,u,low,wr,last,high,eq⟩ := writeAt ha (val.frame fr) pos
    (.inl ⟨by omega,by rw [y];omega⟩) (dst:=textpc%L.saveLimit_12)
    (textstep%L.saveLimit_4 _) (textstep%L.saveLimit_8 _) k
  have size := Entry.Packed.size_le start.kind
  obtain ⟨site,cur⟩ := lowWrite (env:=env) ha.toLive (h.source.keep fr) h.input.suffix (Control.Reference.keep h.cursor fr)
    wr (by rw [span,y];omega)
  have ready : Focus w env shadow r loc lines stop n xs textpc%L.saveLimit_12 t u :=
    ⟨h.ok,h.input,site,last,cur,(h.machine.area.upper (upper.trans high)).count,h.capacity⟩
  have saved : Limits t env.stack.length kind start bound :=
    ⟨narrow,space,wr.preserve (by rw [span,y];omega) (first.same fr.mem) (by rw [span];omega)
      (.inr (by rw [span,y];omega)),wr.bytes (by rw [span,y];omega),x,y⟩
  rw [eq]
  exact selectStep ready saved ((wr.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans dest)) pending (by omega)

/-! Evaluate TO's right operand in the environment returned by the first expression. Keep the saved start across conversion, including a warning. -/

theorem limitOperand (h : Focus w env shadow r loc lines stop n xs textpc%L.saveStart_32 s m)
    (narrow : kind ≠ .double) (first : At s 880 start) (x : start.kind = kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s v)
    (pending : Spec.Pending) (enough : budget {} xs+4088412 ≤ gas) :
    Matches (Related P) (limitValue w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length start
      env (env.state w pending) (.num v,args xs)) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 9
  obtain ⟨g,t,u,low,fr,last,target,eq⟩ :=
    widthOf h dest (dst:=textpc%L.saveStart_36) (textstep%L.saveStart_32 _) j
  rw [eq]
  apply coerce limitSite last (val.frame fr) target pending
    (afterLimit w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length start (args xs))
    (need:=budget {} xs+4088000) (by omega) (by omega)
  intro e a b bound count ready stack mem reg held typed left
  rw [←stack]
  exact saveLimit ready narrow (first.same (mem.trans fr.mem)) x
    (reg.trans ((fr.reg _ (by decide)).trans dest)) held typed pending left

theorem readLimit (h : Focus w env shadow r loc lines stop n xs textpc%L.saveStart_20 s m)
    (narrow : kind ≠ .double) (first : At s 880 start) (x : start.kind = kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (trim : spaces raw = args xs)
    (pending : Spec.Pending) (enough : budget {} xs+4090000+67 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w raw)
      (limitValue w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length start))
      (Console.cycle .terminal gas (.running none m)) := by
  apply Evaluation.atomWithCredit 4090000 h pending _ trim (dst:=textpc%L.saveStart_24) (textstep%L.saveStart_20 _) enough
  intro e ys t u count d g used top result pay
  have ready := Evaluation.focus top
  have low := (top.saved.history _ _ rfl).2.low (h.machine.rep.state.data.pc s.pc)
  have depth := depthEq h.active ready.active low
  have pos := (top.saved.reg _ rfl).trans dest
  change 2328135+4090000+500000*(args ys).length+5*size ys ≤ g+41 at pay
  obtain ⟨j,rfl⟩ := splitGas g 2
  obtain ⟨a,b,fr,last,eq⟩ := operand ready result.result (next:=textpc%L.saveStart_32)
    (textstep%L.saveStart_24 _) (fun a => textstep%L.saveStart_28 a) j
  rw [eq,←used.next,←depth]
  cases result.result with
  | str tag slot => exact last.active.fail Control.Repair.correction .typeMismatch pending (by omega)
  | num held =>
    exact limitOperand last narrow ((keepStart low first).same fr.mem) x
      ((fr.reg _ (by decide)).trans pos) (held.frame fr) pending (by simp only [budget];omega)

/-! Only a valid TO token allows the machine to save the start value and begin the second expression. -/

theorem expectTo (h : Focus w env shadow r loc lines stop n (.keyword .to::xs) textpc%L.saveStart_8 s m)
    (narrow : kind ≠ .double) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (val : Holds s start) (x : start.kind = kind) (pending : Spec.Pending)
    (enough : budget {} (.keyword .to::xs)+3599000 ≤ gas) :
    Matches (Related P) (afterStart w ⟨loc,rest (.keyword .to::xs),lines⟩ (name i kind) env.stack.length
      (args (.keyword .to::xs)) env (env.state w pending) start)
      (Console.cycle .terminal gas (.running none m)) := by
  have size := Entry.Packed.size_le start.kind
  obtain ⟨j,rfl⟩ := splitGas gas 82
  obtain ⟨g,a,b,left,wr,ha,upper,run⟩ := writeAt h.active val (j:=880) (addr:=880) rfl
    (.inr ⟨by decide,by omega⟩) (dst:=textpc%L.saveStart_16)
    (textstep%L.saveStart_8 _) (textstep%L.saveStart_12 _) j
  obtain ⟨site,cur⟩ := lowWrite (env:=env) h.active.toLive h.source h.input.suffix h.cursor wr (by rw [span];omega)
  have here : Focus w env shadow r loc lines stop n (.keyword .to::xs) textpc%L.saveStart_16 a b :=
    ⟨h.ok,h.input,site,ha,cur,(h.machine.area.upper upper).count,h.capacity⟩
  have used := consumedKey h.input.toTail.toTokens
  have short := used.shorter
  have bytes := used.bytes
  have cost := Evaluation.skipNext h.input.toTail
  obtain ⟨k,rfl⟩ := splitGas g (skipCost xs)
  obtain ⟨t,u,fr,last,eq⟩ := nextKey here (dst:=textpc%L.saveStart_20) (textstep%L.saveStart_16 _) k
  rw [run,eq,show args (.keyword .to :: xs) = .keyword .to :: args xs from rfl,afterStart,←used.next]
  exact readLimit last narrow ((wr.bytes (by rw [span];omega)).same fr.mem) x
    ((fr.reg _ (by decide)).trans ((wr.reg _ (by decide)).trans dest))
    (Expression.trimmed h.input.toTail.toTokens.tail).symm pending (by simp only [budget] at enough ⊢;omega)

theorem saveStart (h : Focus w env shadow r loc lines stop n xs textpc%L.saveStart s m)
    (narrow : kind ≠ .double) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (val : Holds s start) (x : start.kind = kind) (pending : Spec.Pending)
    (enough : budget {} xs+3599002 ≤ gas) :
    Matches (Related P) (afterStart w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length (args xs)
      env (env.state w pending) start) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,fr,last,eq⟩ := h.require (keywordByte .to) textpc%L.saveStart_8
    (textstep%L.saveStart _) (fun a => textstep%L.saveStart_4 a) j
  rw [eq]
  by_cases found : head xs = keywordByte .to
  · rw [ite_eq_left found] at last
    obtain ⟨ys,rfl⟩ := (Conditional.leadingKey h.input.toTail.toTokens).mp found
    exact expectTo last narrow ((fr.reg _ (by decide)).trans dest) (val.frame fr) x pending (by omega)
  rw [ite_eq_right found] at last
  rw [afterStart]
  · exact last.active.syntaxError Control.Repair.correction pending (by omega)
  exact fun ts eq => found ((keywordHead h.input.toTail.toTokens .to).mp ⟨ts,eq⟩)

end GWBasic.Proofs.Text.Loop
