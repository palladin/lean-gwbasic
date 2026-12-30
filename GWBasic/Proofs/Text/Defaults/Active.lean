import GWBasic.Proofs.Text.Defaults.Map
import GWBasic.Proofs.Text.Control.Tail
import GWBasic.Proofs.Text.Statement.Command
import GWBasic.Proofs.Text.Statement.Limits

/-! The default type byte is disjoint from both a direct command
and a stored record, even when execution resumes halfway through it. -/

namespace GWBasic.Proofs.Text.Defaults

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

variable {i : Nat}

theorem size (a : Tail r xs) : (packed xs).length ≤ (Statement.code r.origin).length := by
  obtain ⟨ds,eq⟩ := a.suffix.trans r.suffix
  rw [Statement.code,←eq,List.flatMap_append,List.length_append]
  exact Nat.le_add_left _ _

theorem lower (h : SourceAt w shadow r s loc lines last) :
    1024 + (Statement.code r.origin).length ≤ last := by
  cases h with
  | direct =>
    unfold Fragment.stop
    omega
  | @stored pre post =>
    change 1024 + (Statement.code r.origin).length ≤
      1024 + (Interactive.Entry.Store.Extended.records (pre.map Row.encoded)).length + 2 + (Statement.code r.origin).length
    omega

theorem cursor (hi : i < 26) (h : SourceAt w shadow r s loc lines last) (a : Tail r xs)
    (cur : Cursor last (packed xs) s) : Cursor last (packed xs) (write s i) := by
  have fit := cur.fits
  have pos := lower h
  have len := size a
  exact ⟨fit,cur.size,outside cur.data hi (by simp only [List.length_append,List.length_singleton];omega)
    (.inr (by omega)),cur.ptr,cur.head⟩

theorem source (hi : i < 26) (h : SourceAt w shadow r s loc lines last) :
    SourceAt w shadow r (write s i) loc lines last := by
  cases h with
  | direct buf =>
    have le := Statement.code_bound r.origin
    exact .direct (outside buf hi (by simp only [List.length_append,List.length_singleton];omega)
      (.inr (by decide)))
  | stored p b mode n => exact .stored p b mode n

theorem active (hi : i < 26) (h : Active w env shadow loc lines pc s m)
    (rep : Block.Represents (located dst (write s i)) u)
    (upper : CPU.PreservesUpper m.data u.data) :
    Active w (update env i) shadow loc lines dst (write s i) u := by
  exact ⟨⟨saved h.saved hi upper,preserveStore h.stored hi,h.limit,
    ⟨rep,upper.base.trans h.here.base,upper.stack.trans h.here.stack,
      (upper.memory _ _ (by decide) (by decide)).trans h.here.slot,
      ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩⟩,
    h.origin.keep rfl rfl rfl,h.column,h.frames.preserve
      (fun buf region => outside buf hi (by omega) (by omega))⟩

structure At (w : Spec.Workspace) (env : Runtime) (shadow : Spec.Workspace)
    (r : Fragment) (loc : Option Nat) (lines : List Spec.Line) (last : Nat) (xs : Code)
    (pc : Int64) (s : CPU.State) (m : MachineState) : Prop where
  live : Active w env shadow loc lines pc s m
  src : SourceAt w shadow r s loc lines last
  cur : Cursor last (packed xs) s

theorem At.store (h : At w env shadow r loc lines last xs textpc%L.defLetter s m)
    (a : Tail r xs) (hi : i < 26) (base : s.get .X19 = 912)
    (idx : s.get .X3 = .ofNat 64 i) (val : s.get .X0 = 8) (gas : Nat) :
    ∃ b, At w (update env i) shadow r loc lines last xs textpc%L.defLetter_4 (write s i) b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨b,rep,upper,same⟩ := written h.live.here.rep i hi base idx val gas
  exact ⟨b,⟨active hi h.live rep upper,source hi h.src,cursor hi h.src a h.cur⟩,same⟩

end GWBasic.Proofs.Text.Defaults
