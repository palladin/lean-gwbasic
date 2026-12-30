import GWBasic.Spec.Variables
import GWBasic.Proofs.Interactive.Display.Scratch
import GWBasic.Proofs.Text.Expression.Entry

/-! A statement can keep a register and its workspace across a nested
expression. An expression may allocate fresh variables but cannot
overwrite an older one, the screen fields, or the statement's saved
values and stack frames below the heap. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame)
open Kraken.AArch64 (MachineData XReg)

inductive Growth (base : Spec.Environment) : Spec.Environment → Prop
  | start : Growth base base
  | add {env : Spec.Environment} (b : Spec.Binding) (older : Growth base env)
      (fresh : env.lookup b.name (!b.dimensions.isEmpty) = none) :
      Growth base {env with bindings := b :: env.bindings}

structure Caller where
  two : Option Word := none
  base : Option (Spec.Environment × MachineData) := none

namespace Caller

def Fields (d e : MachineData) : Prop :=
  ∀ (i : Word) (k : Nat), 65992 ≤ i.toNat → i.toNat + k ≤ 66032 →
    Mem.loadBytes e.dmem i k = Mem.loadBytes d.dmem i k

/-- The caller keeps its control stack and FOR start value during evaluation. -/
structure Keep (s t : CPU.State) : Prop where
  bytes : ∀ {i bs}, bytesAt s i bs → 256 ≤ i → i + bs.length ≤ 912 → bytesAt t i bs

structure Memory (d e : MachineData) (t : CPU.State) : Prop where
  fields : Fields d e
  low : ∀ {s}, CPU.DataRep s d → Keep s t

structure Live (c : Caller) (env : Spec.Environment) (s : CPU.State) (d : MachineData) : Prop where
  reg : ∀ x, c.two = some x → s.get .X2 = x
  history : ∀ before start, c.base = some (before,start) → Growth before env ∧ Memory start d s

variable {c : Caller} {s t : CPU.State} {env : Spec.Environment}
  {d e : MachineData} {n : Nat} {rs : List XReg}

theorem Fields.kept (k : Temps.Kept n d e) : Fields d e :=
  fun i j lo hi => k.memory _ _ (by omega) (by omega) (.inr (by omega))
    (.inl (by unfold Temps.start;omega))

theorem Fields.upper (k : CPU.PreservesUpper d e) : Fields d e :=
  fun i j lo hi => k.memory _ _ (by omega) (by omega)

theorem Fields.trans {f} (h : Fields d e) (h' : Fields e f) : Fields d f :=
  fun i j lo hi => (h' i j lo hi).trans (h i j lo hi)

theorem Keep.same (mem : t.mem = s.mem) : Keep s t :=
  ⟨fun buf _ _ => buf.same mem⟩

theorem Keep.scratch {a : Nat} (h : Interactive.Entry.Scratch a s t rs) (fits : 912 ≤ a := by decide) :
    Keep s t := ⟨fun buf _ hi => h.low buf (Nat.le_trans hi fits)⟩

theorem Memory.start (rep : CPU.DataRep s d) (fields : Fields d e)
    (low : Keep s t) : Memory d e t := by
  refine ⟨fields,?_⟩
  intro u other
  constructor
  intro i bs buf lo fits
  apply low.bytes _ lo fits
  intro j hj
  have bound : (BitVec.ofNat 64 (i+j)).toNat < 65536 := by rw [BitVec.toNat_ofNat];omega
  have eq := (rep.mem _ bound).symm.trans (other.mem _ bound)
  rw [CPU.State.read,small_mask (by omega),List.cons.inj (Option.some.inj eq) |>.1]
  simpa only [CPU.State.read,small_mask (show i+j < 65536 by omega)] using buf j hj

theorem Memory.trans {f} (h : Memory d e s) (fields : Fields e f)
    (low : Keep s t) : Memory d f t :=
  ⟨h.fields.trans fields,fun rep => ⟨fun buf lo hi => low.bytes ((h.low rep).bytes buf lo hi) lo hi⟩⟩

theorem empty : Live {} env s d := ⟨by simp,by simp⟩

theorem Live.keep (h : Live c env s d) (reg : t.get .X2 = s.get .X2)
    (fields : Fields d e) (low : Keep s t) : Live c env t e := by
  refine ⟨fun x eq => reg.trans (h.reg x eq),?_⟩
  intro b a eq
  obtain ⟨growth,mem⟩ := h.history b a eq
  exact ⟨growth,mem.trans fields low⟩

theorem Live.frame (h : Live c env s d) (fr : Frame s t rs) (fields : Fields d e)
    (two : XReg.X2 ∉ rs ∨ c.two = none := by first | exact .inl (by decide) | exact .inr rfl) :
    Live c env t e := by
  rcases two with safe|free
  · exact h.keep (fr.reg _ safe) fields (.same fr.mem)
  · exact ⟨by simp [free],fun b a eq => ⟨(h.history b a eq).1, (h.history b a eq).2.trans fields (.same fr.mem)⟩⟩

theorem Live.free (h : Live c env s d) (fields : Fields d e) (low : Keep s t) :
    Live {c with two:=none} env t e :=
  ⟨by simp,fun b a eq => ⟨(h.history b a eq).1,(h.history b a eq).2.trans fields low⟩⟩

end Caller

end GWBasic.Proofs.Text.Expression
