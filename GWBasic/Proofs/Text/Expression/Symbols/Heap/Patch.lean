import GWBasic.Proofs.Text.Expression.Symbols.Heap.Header

/-! Track exactly which interval of low memory may change while a binding is created. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (contains occupied entries entry chars view)
open ImageIndex (opcode codeSize)
variable {row : Binding} {older rows : List Binding} {x y : Word} {ptr off : Nat}

variable {ctx : Context st dst ret}

variable {dims : List Nat} {ans : Option Nat}

open Spec.Action (resolve allocate)
variable {done : Action.Done (Binding × Nat)}

open Interactive.Entry (Writes get_write byte_widen)


abbrev clobbers : List XReg := [.X0,.X3,.X14,.X16,.X19,.X27]

structure Patch (s t : CPU.State) (lo hi : Nat) : Prop where
  read : ∀ i, i < 65536 → (i < lo ∨ hi ≤ i) → t.read (.ofNat 64 i) = s.read (.ofNat 64 i)
  reg : ∀ r, r ∉ clobbers → t.get r = s.get r

namespace Patch

variable {lo hi : Nat} {z : CPU.State}

theorem trans (h : Patch s t lo hi) (k : Patch t z lo hi) : Patch s z lo hi :=
  ⟨fun i b a => (k.read i b a).trans (h.read i b a),fun r a => (k.reg r a).trans (h.reg r a)⟩

theorem frame (h : Frame s t rs) (sub : rs ⊆ clobbers := by decide) : Patch s t lo hi :=
  ⟨fun _ _ _ => by rw [CPU.State.read,h.mem];rfl,(h.weaken sub).reg⟩

theorem written (h : Writes s t p bs rs) (fit : p+bs.length ≤ 65536) (left : lo ≤ p)
    (right : p+bs.length ≤ hi) (sub : rs ⊆ clobbers := by decide) : Patch s t lo hi := by
  refine ⟨fun i lt away => ?_,(h.weaken sub).reg⟩
  have buf : bytesAt s i [s.read (.ofNat 64 i)] := bytesAt.cons.mpr ⟨rfl,bytesAt.nil⟩
  exact (bytesAt.cons.mp (h.preserve fit buf (by simp;omega) (by simp;omega))).1

theorem keep (h : Patch s t lo hi) (buf : bytesAt s i bs) (fit : i+bs.length ≤ 65536)
    (apart : i+bs.length ≤ lo ∨ hi ≤ i) : bytesAt t i bs := by
  intro j lt
  rw [h.read _ (by omega) (by omega)]
  exact buf j lt

theorem expand {l r : Nat} (h : Patch s t lo hi) (a : l ≤ lo) (b : hi ≤ r) : Patch s t l r :=
  ⟨fun i fit away => h.read _ fit (by omega),h.reg⟩

end Patch

def payloadSize (sym : Symbol) (ix : List Nat) := (fresh sym ix).size - 56

theorem total (sym : Symbol) (lim : Indices ix) : 56 + payloadSize sym ix = (fresh sym ix).size :=
  Nat.add_sub_of_le (Nat.le_of_lt (amount sym lim).1)

structure Built (s : CPU.State) (p : Nat) (sym : Symbol) (ix : List Nat) (rows : List Binding) : Prop where
  head : bytesAt s p (prefixBytes sym ix rows)
  dims : bytesAt s (p+6) (dimensionsBytes ix)
  spelling : bytesAt s (p+10) (chars sym.name)
  zeros : bytesAt s (p+56) (List.replicate (payloadSize sym ix) 0)

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
