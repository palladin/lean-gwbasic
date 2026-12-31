import GWBasic.Proofs.Text.Expression.Symbols.Heap.Header

/-! Track exactly which interval of low memory may change while a binding is created. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry (Frame)
open Interactive.Entry.Flow (head size)
open Kraken.AArch64 (XReg)
open Statement (Fragment)
open Spec (Symbol)

variable {s t : CPU.State} {a i j p : Nat} {r : Fragment} {b : UInt8} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat} {bs : List UInt8}

namespace Heap

open Spec (Binding)
open Variables (chars)
open Interactive.Entry (Writes)

variable {rows : List Binding} {dims : List Nat}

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
