import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Quotient

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Correction)
open Interactive.Entry (Frame get_put splitGas compared)
open Kraken.AArch64 (MachineState XReg)
open Temps (At)
open Spec (Datum Code Value Evaluation)
open Spec.Session (perform)
open Spec.MBF (magnitude)
open Spec.Power
open Interactive.Entry.Packed (Number Holds signWord)

variable {s t : CPU.State} {m u : MachineState} {pc dst : Int64} {a n i j gas need : Nat}
  {b : UInt8} {x y : Value} {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code}
  {pending : Spec.Pending} {P : Invariant} {k : Action.Done Datum} {p bits : Nat} {neg : Bool}

namespace Integer

open Entry (compared_lt)

variable {ep : Int64} {z : Value} {pair : Value × Bool} {num e : Nat} {power : Int}

/-! Use the exact division-by-zero diagnostic or run the digit divider on the nonzero accumulator. -/

theorem negative (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.integerReady_8 s m)
    (single : y.kind = .single) (num : Number .single (magnitude y) s)
    (sign : s.get .X23 = signWord y.negative) (enough : budget st xs+604 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated (inverse y)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have p := Path.step (textstep%L.integerReady_8 s)
  have cond : (s.get .X17 == 0) = true ↔ (magnitude y).m = 0 := by
    rw [beq_iff_eq,←BitVec.toNat_inj,num.mantissa];rfl
  simp only [cond] at p
  by_cases zero : (magnitude y).m = 0
  · rw [ite_eq_left zero] at p
    have q := extendStep (extendStep p (textstep%L.zeroPowerNegative _)) (textstep%L.zeroPowerNegative_4 _)
    have path : Concludes 3 textpc%L.integerReady_8 s (inverse y) := by
      rw [inverse,ite_eq_left zero]
      refine ⟨_,_,?_,q,.divide ?_ ?_⟩
      · keep_registers
      · simp [get_put];exact num.code
      simp [get_put]
    exact path.run repair pending k h (by omega) cont
  rw [ite_eq_right zero] at p
  have q := extendStep (extendStep (extendStep (extendStep p (textstep%L.integerReady_12 _)) (textstep%L.integerReady_16 _)) (textstep%L.integerReady_20 _)) (textstep%L.integerReady_24 _)
  simp only [get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,num.exponent] at q
  obtain ⟨j,rfl⟩ := splitGas gas 5
  obtain ⟨g,u,le,hu,upper,eq⟩ := h.machine.walk q j
  let t := ((s.put .X16 2147483648).put .X7 258).put .X14 (258 - BitVec.ofInt 64 (magnitude y).e)
  have f : Frame s t [.X7,.X14,.X16] := by unfold t;keep_registers
  have run := quotient (s := t) (y := y) ((f.reg _ (by decide)).trans num.code)
    ((f.reg _ (by decide)).trans sign) (by simp [t,get_put]) (by simp [t,get_put])
    (by rw [f.reg _ (by decide),num.mantissa]) single zero (gas := g) (need := budget st xs) (by omega)
  rw [eq]
  exact delivery repair pending k (h.move f hu upper) run cont

/-! At the stop bit, return the accumulator unchanged for a nonnegative exponent and invert it for a negative exponent. -/

theorem finish (h : State s x power 0) :
    ∃ t, Frame s t [.X0,.X3] ∧ Path 4 textpc%L.integerBit s
      (if power < 0 then textpc%L.integerReady_8 else textpc%L.atomReady) t := by
  have p := steps% L.integerBit .. L.integerBit_4 from s
  simp only [get_put,ite_true,h.bits,done,beq_self_eq_true] at p
  have q := extendStep (extendStep p (textstep%L.integerReady _)) (textstep%L.integerReady_4 _)
  simp only [get_put,ite_true,reduceCtorEq,ite_false,h.both,exponentSign] at q
  split
  · rename_i neg
    rw [decide_eq_true neg] at q
    refine ⟨_,?_,q⟩
    keep_registers
  · rename_i pos
    rw [decide_eq_false pos] at q
    refine ⟨_,?_,q⟩
    keep_registers

theorem stop (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.integerBit s m)
    (state : State s x power 0) (single : y.kind = .single) (num : Number .single (magnitude y) s)
    (sign : s.get .X23 = signWord y.negative) (enough : budget st xs+608 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated (integer.go x power 0 y)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨t,fr,path⟩ := finish state
  obtain ⟨i,rfl⟩ := splitGas gas 4
  obtain ⟨g,u,le,hu,upper,eq⟩ := h.machine.walk path i
  have sg := (fr.reg _ (by decide : XReg.X23 ∉ [XReg.X0,.X3])).trans sign
  rw [eq,integer.go]
  split
  · rename_i lt
    rw [ite_eq_left lt] at hu
    rw [inverseSpec single]
    exact negative repair pending k (h.move fr hu upper) single (num.frame fr) sg (by omega) cont
  · rename_i ge
    rw [ite_eq_right ge] at hu
    have held : Holds t y := by
      refine ⟨sg,?_⟩
      cases y with
      | integer | double => cases single
      | single => exact num.frame fr
    exact cont (h.move fr hu upper) ⟨.num held,fun _ => nofun⟩ (by omega)

/-! A successful product continues at the saved instruction with a single. Overflow returns immediately, even when more bits remain. -/

def use (next : Value → Evaluation Value) (result : Value × Bool) :=
  if result.2 then Evaluation.overflow (.ok result.1) else next result.1

def afterSquare (x : Value) (power : Int) (i : Nat) (y : Value) :=
  if power.natAbs.testBit i then use (integer.go x power i) (Value.binary .times y x)
  else integer.go x power i y

theorem step (x y : Value) (power : Int) (i : Nat) :
    integer.go x power (i+1) y = use (afterSquare x power i) (Value.binary .times y y) := by
  rw [integer.go]
  unfold use afterSquare
  cases Value.binary .times y y with
  | mk z b =>
    cases b
    · simp only [Bool.false_eq_true,ite_false]
      split
      · cases Value.binary .times z x;rfl
      rfl
    rfl

theorem resume (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (state : State s x power i) (path : Times n need gas pc ep s m neg pair)
    (enough : budget st xs+65 ≤ need)
    (cont : Result P w shadow r loc lines last dst st n xs pending k)
    (next : Value → Evaluation Value)
    (pass : ∀ {t u z g}, Top w env shadow r loc lines last dst st n xs ep t u →
      State t x power i → Holds t z → z.kind = .single → (neg = false → z.negative = false) → need ≤ g →
      Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated (next z)) k)
        (Console.cycle .terminal g (.running none u))) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated (use next pair)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨_,g,atPC,t,u,le,fr,after,upper,res,eq⟩ := path
  rw [eq]
  cases res with
  | ok held single pos => exact pass (h.move fr after upper) (state.keep fr) held single pos le
  | overflow tag sign => exact deliver repair pending k (h.move fr after upper) (.warn tag sign) (by omega) cont

def Loop (P : Invariant) (i : Nat) :=
  ∀ {w shadow env r loc lines last dst st n xs s m gas x y power}
    (pending : Spec.Pending) (k : Action.Done Datum),
    Top w env shadow r loc lines last dst st n xs textpc%L.integerBit s m →
    State s x power i → i ≤ 16 → y.kind = .single → Number .single (magnitude y) s →
    (i = 0 → s.get .X23 = signWord y.negative) → budget st xs + 608 + 112*i ≤ gas →
    Result P w shadow r loc lines last dst st n xs pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated (integer.go x power i y)) k)
      (Console.cycle .terminal gas (.running none m))

/-! Induction on the remaining exponent bits accounts for all taken and skipped products and every early exit. -/

theorem advance (loop : Loop P i) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.skipProduct s m)
    (state : State s x power (i+1)) (lo : i < 16) (held : Holds s y) (single : y.kind = .single)
    (enough : budget st xs+610+112*i ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated (integer.go x power i y)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have p := steps% L.skipProduct .. L.skipProduct_4 from s
  rw [state.bits,nextBits power lo] at p
  let t := s.put .X16 (bitsOf power i)
  have f : Frame s t [.X16] := Frame.refl.put (by decide)
  have st' : State t x power i :=
    ⟨state.single,by rw [f.reg _ (by decide),state.mant],(f.reg _ (by decide)).trans state.expo,
     (f.reg _ (by decide)).trans state.both,by simp [t,get_put],(f.reg _ (by decide)).trans state.width⟩
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨g,u,le,hu,upper,eq⟩ := h.machine.walk p j
  rw [eq]
  exact loop pending k (h.move f hu upper) st' (by omega) single
    (Entry.Scan.Extended.Arithmetic.number (p := .single) (held.frame f) single).1
    (fun _ => (held.frame f).1) (by omega) cont

theorem select (repair : Correction P) (loop : Loop P i) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.integerBit_24 s m)
    (state : State s x power (i+1)) (lo : i < 16) (held : Holds s y) (single : y.kind = .single)
    (pos : y.negative = false) (enough : budget st xs+665+112*i ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (evaluated (afterSquare x power i y)) k) (Console.cycle .terminal gas (.running none m)) := by
  have p := steps% L.integerBit_24 .. L.integerBit_28 from s
  simp only [compared_lt,state.bits,Bool.not_eq_true',decide_eq_false_iff_not,highBit power lo] at p
  have f : Frame s (compared s .X16 0) [] := Frame.refl.cmp
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨g,u,le,hu,upper,eq⟩ := h.machine.walk p j
  rw [eq,afterSquare]
  split
  · rename_i bit
    rw [ite_eq_right (fun k => k bit)] at hu
    have num := (Entry.Scan.Extended.Arithmetic.number (p := .single) held single).1
    have path := multiplyBase hu (state.keep f) single (num.frame f) pos (gas := g)
      (need := budget st xs + 610 + 112*i) (by omega)
    apply resume repair pending k (h.move f hu upper) (state.keep f) path (by omega) cont
    intro t u z g h' st' val kind _ le'
    exact advance loop pending k h' st' lo val kind le' cont
  · rename_i off
    rw [ite_eq_left off] at hu
    exact advance loop pending k (h.move f hu upper) (state.keep f) lo (held.frame f) single (by omega) cont

theorem loop (repair : Correction P) (i : Nat) : Loop P i := by
  induction i with
  | zero =>
    intro w shadow env r loc lines last dst st n xs s m gas x y power pending k h state _ single num sg enough cont
    exact stop repair pending k h state single num (sg rfl) (by omega) cont
  | succ i ih =>
    intro w shadow env r loc lines last dst st n xs s m gas x y power pending k h state lo single num _ enough cont
    rw [step]
    have path := squaring h.machine state lo single num (need := budget st xs+665+112*i) (gas := gas) (by omega)
    apply resume repair pending k h state path (by omega) cont
    intro t u z g h' st' val kind pos le
    exact select repair ih pending k h' st' lo val kind (pos rfl) le cont

end Integer
end GWBasic.Proofs.Text.Expression.Binary.Power
