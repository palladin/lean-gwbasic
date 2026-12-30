import GWBasic.Proofs.Text.Evaluation.Focus

/-! Return the full expression state to the statement. A raw argument may start with spaces and therefore have a larger parse depth. -/

namespace GWBasic.Proofs.Text.Evaluation

open Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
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


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}


def outer (env : Spec.Environment) (s : CPU.State) (d : MachineData) : Stack :=
  {caller := {two := some (s.get .X2), base := some (env,d)}}

def Result (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (xs : Code) (dst : Int64) (pending : Spec.Pending)
    (k : Success) (st : Stack) : Prop :=
  ∀ {env ys s m n v gas}, Consumed xs ys → Top w env shadow r loc lines last dst st n ys dst s m →
    ValueAt 0 n s m.data v → budget st ys ≤ gas+41 →
    Matches (Related P) (k env (env.state w pending) (v,args ys))
      (Console.cycle .terminal gas (.running none m))

theorem trimParse (w : Spec.Workspace) (n : Nat) (raw : Code) (input : Input r xs) (trim : spaces raw = args xs) :
    Spec.Expression.parse w n 0 raw = Spec.Expression.parse w n 0 (args xs) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Spec.Expression.parse,Spec.Expression.parse]
    rw [trim,input.spaces]

/-- Use the same top-level parser when the caller has saved local values
on the native stack and strings in earlier temporary slots. The parser
preserves both while allocating the result above the caller's floor. -/
theorem evaluate {st : Stack}
    (top : Top w env shadow r loc lines last dst st n xs textpc%L.unary s m)
    (init : Init s) (empty : st.bytes = [])
    (pending : Spec.Pending) (k : Success) (trim : spaces raw = args xs)
    (enough : budget st xs+60 ≤ gas)
    (cont : Result P w shadow r loc lines last xs dst pending k st) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w raw) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have length : (args xs).length ≤ raw.length := by
    rw [←trim,spaces]
    exact (List.dropWhile_suffix _).length_le
  rw [Spec.Expression.read,trimParse _ _ _ top.input trim]
  have parse : Parse P (4*raw.length+4) := (recursion (P:=P) Control.Repair.correction (named Control.Repair.correction)
    (Binary.infixCase (Binary.applyOp Control.Repair.correction)) (4*raw.length+4)).1
  apply parse pending k top init (.outer empty) (by omega) enough
  intro env ys count s m v gas used idle ready result pay
  obtain ⟨left,rfl⟩ := splitGas gas 41 (by unfold budget at pay;omega)
  obtain ⟨g,t,u,le,f,after,kept,run⟩ := Empty.done ready.machine (by have a := ready.stack.top;rw [empty] at a;exact a) ready.cursor.head idle.all left
  rw [ready.link] at after
  rw [run]
  exact cont used (ready.move f after kept) ((result.keep f kept).weaken (Nat.zero_le _)) (by omega)

/-- A statement can reserve instructions for its continuation. The parser's
budget accounts separately for the unconsumed source and the reservation. -/
theorem atomWithCredit (credit : Nat) (h : Focus w env shadow r loc lines last n xs pc s m)
    (pending : Spec.Pending) (k : Success)
    (trim : spaces raw = args xs)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.atom (s.put .X30 dst.toUInt64.toBitVec)))
    (enough : budget {} xs+credit+67 ≤ gas)
    (cont : Result P w shadow r loc lines last xs dst pending k {outer env s m.data with credit})
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w raw) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 7
  obtain ⟨a,b,fr,last',init,empty,ret,upper,eq⟩ := Temps.enter h.machine bl j plain
  have top : Top w env shadow r loc lines last dst {outer env s m.data with credit} n xs textpc%L.unary a b :=
    ⟨h.ok,h.input,h.source.keep fr,(Kept.upper (n:=n) upper).active fr h.active last',
      keep h.cursor fr,last'.area.count,h.capacity,⟨bytesAt.nil,empty,Nat.zero_le _,by simp [outer],
      ⟨by simp [outer],by simp [outer],by simp [outer],by simp [outer]⟩⟩,
      by have := h.input.length;change 2 * 0 + 11 * (args xs).length ≤ 11 * 255;omega,ret,
      by have := h.input.length;change 196608 + 256 + 128 * (args xs).length ≤ 262144;omega,
      ⟨by intro x eq;cases Option.some.inj eq;exact fr.reg _ (by decide),
       by
         intro e d eq
         obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
         exact ⟨.start,.start (h.machine.rep.state.data.pc s.pc) (.upper upper) (.same fr.mem)⟩⟩⟩
  rw [eq]
  exact evaluate top init rfl pending k trim (by
    simp only [budget] at enough ⊢
    omega) cont

theorem atom (h : Focus w env shadow r loc lines last n xs pc s m)
    (pending : Spec.Pending) (k : Success)
    (trim : spaces raw = args xs)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.atom (s.put .X30 dst.toUInt64.toBitVec)))
    (enough : budget {} xs+67 ≤ gas)
    (cont : Result P w shadow r loc lines last xs dst pending k (outer env s m.data))
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w raw) k)
      (Console.cycle .terminal gas (.running none m)) := by
  exact atomWithCredit 0 h pending k trim bl enough cont plain

theorem bound (h : Input r xs) : budget {} xs+67 ≤ 131499998 := by
  have := h.length
  have := h.bytes
  change 2328135 + 0 + 500000 * (args xs).length + 5 * size xs + 67 ≤ 131499998
  omega

end GWBasic.Proofs.Text.Evaluation
