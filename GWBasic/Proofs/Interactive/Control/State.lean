import GWBasic.Proofs.Interactive.Control.Stack
import GWBasic.Proofs.Interactive.Display.Newline

/-! State shared by a BASIC statement, a listing and a break handler.
The origin in X12 and X24 is independent of the current editing line
in X9. The source pending action is immaterial inside a statement. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Workspace)
open Store (Valid start records)

abbrev Match (r : Running) (source : Spec.Response) (machine : Cycle Model.State) : Prop :=
  Matches (Related r) (mapNext Spec.Session.resumeBasic source) machine

def mode (origin : Option Nat) : Word := if origin.isSome then 1 else 0

structure Active (s : Spec.State) (origin : Option Nat) (m : CPU.State) (reservedSlots : Nat := 0) : Prop where
  valid : Valid s.work
  stored : Stored s.work m
  limit : m.get .X11 = .ofNat 64 (start s.work.lines)
  width : s.column ≤ 80
  column : m.get .X13 = .ofNat 64 s.column
  direct : m.get .X24 = mode origin
  frames : Stack.Represents s.work.lines s.stack m reservedSlots
  location : ∀ n, origin = some n → n ≤ 65529 ∧ m.get .X12 = .ofNat 64 n

/-- Workspace and statement origin. X13 holds the output column. -/
abbrev stateRegs : List XReg := [.X9, .X11, .X24, .X12]
abbrev live := stateRegs ++ [.X13]

variable {r : Running} {s : Spec.State} {loc : Option Nat} {m t : CPU.State} {rs : List XReg}

variable {d : Nat}

theorem Active.col (h : Active s loc m d) (fr : Frame m t rs)
    {column : Nat} (width : column ≤ 80) (value : t.get .X13 = .ofNat 64 column)
    (keep : ∀ q ∈ stateRegs, q ∉ rs := by decide) :
    Active {s with column} loc t d := by
  have limit := (fr.reg .X11 (keep _ (by decide))).trans h.limit
  have mem := transfer h.stored fr.mem (fr.reg _ (keep _ (by decide)))
    (by rw [← program_size]; exact limit)
  refine ⟨h.valid, mem, limit, width, value, (fr.reg _ (keep _ (by decide))).trans h.direct, h.frames.same fr.mem, ?_⟩
  intro n eq
  have line := h.location n eq
  exact ⟨line.1, (fr.reg _ (keep _ (by decide))).trans line.2⟩

theorem Active.keep (h : Active s loc m d) (fr : Frame m t rs)
    (keep : ∀ q ∈ live, q ∉ rs := by decide) : Active s loc t d :=
  h.col fr h.width ((fr.reg _ (keep _ (by decide))).trans h.column)
    (fun q hq => keep q (List.mem_append_left _ hq))

theorem Active.link (h : Active s loc m d) (v : Word) : Active s loc (m.put .X30 v) d :=
  h.keep (rs := [.X30]) (Frame.refl.put (by decide))

theorem Active.cmp (h : Active s loc m d) (q : XReg) (v : Word) :
    Active s loc (compared m q v) d := h.keep (rs := []) Frame.refl.cmp

theorem Active.located (h : Active s loc m d) (pc : Int64) : Active s loc (located pc m) d :=
  h.keep (rs := []) ⟨rfl, fun _ _ => rfl⟩

theorem Active.pending (h : Active s loc m d) (p : Spec.Pending) :
    Active {s with pending := p} loc m d :=
  ⟨h.valid, h.stored, h.limit, h.width, h.column, h.direct, h.frames, h.location⟩

theorem output_append (xs ys : List UInt8) (rest : Cycle α) :
    output (xs ++ ys) rest = output xs (output ys rest) := List.foldr_append

theorem Match.output {x : Spec.Response} {y : Cycle Model.State}
    (bs : List UInt8) (h : Match r x y) : Match r (Core.output bs x) (Core.output bs y) := by
  unfold Match
  rw [map_output]
  exact output_match bs h

theorem Match.accept {w : Workspace} (valid : Valid w) (stored : Stored w m) :
    Match r (Spec.accept w) (.pure (.next (Model.accept [] m))) :=
  .next (.input ⟨valid, stored⟩ LineOK.empty)

theorem Match.start {x : Spec.Response} {y : Cycle Model.State}
    (col : Nat) (h : Match r x y) :
    Match r (Spec.startLine col x) (Core.output (Display.margin col) y) := by
  rw [Display.start_spec]
  exact Match.output _ h

end GWBasic.Proofs.Interactive.Entry.Flow
