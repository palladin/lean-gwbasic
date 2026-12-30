import GWBasic.Proofs.Text.Frames.Drop

/-! Recover the saved bytes from the original command buffer or a program record, including the terminating zero. -/

namespace GWBasic.Proofs.Text.Control.Stack

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas encoded read_put compared compared_ge leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}

open Interactive.Entry (Writes)
open Interactive.Entry.Flow.Stack (base count word savedBytes Retains)
open Interactive.Entry.Flow.Stack.Extended
open Statement (Rest)
variable {fs : List Spec.Frame} {i j n a cost : Nat} {b : UInt8} {bs : List UInt8}
  {rs : List XReg} {p : Spec.Cursor} {r : Fragment} {v : CPU.State}
variable {f : Spec.Frame} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (mode)
open Interactive.Entry.Flow renaming address → positionOf
variable {row : Nat}

theorem siteBounds (live : Live w env shadow pc s m)
    (site : Frames.Site w shadow r s loc lines stop row) :
    row < 65536 ∧ loc.getD 0 < 65536 ∧ (row = 0 ↔ loc = none) ∧
    ∃ a, bytesAt s a (Statement.code r.origin ++ [0]) ∧ 1024 ≤ a ∧
      a + (Statement.code r.origin).length = stop ∧ stop < 63600 := by
  cases site with
  | direct buf =>
    refine ⟨by decide,by decide,by simp,61440,buf,by decide,rfl,?_⟩
    have := Statement.code_bound r.origin
    unfold Fragment.stop;omega
  | @stored pre post pos =>
    have recAt := live.recordAt pos
    have small := recAt.small
    have fits := recAt.fits
    rw [Interactive.Entry.Store.Extended.record_length] at fits
    change address pre + (3 + (Statement.code r.origin).length) ≤ 61324 at fits
    have lo : 1024 ≤ address pre := Nat.le_add_right _ _
    have data := recAt.bytes
    rw [record,List.append_assoc] at data
    exact ⟨by omega,by simpa using (by omega : r.origin.number < 65536),by simp;omega,
      address pre + 2,(bytesAt.append.mp data).2,by omega,rfl,by omega⟩

theorem buffer (live : Live w env shadow pc s m)
    (site : Frames.Site w shadow r s loc lines stop row) (suffix : List.IsSuffix xs r.encoded.body) :
    1024 ≤ stop - (packed xs).length ∧ stop < 63600 ∧
    bytesAt s (stop - (packed xs).length) (packed xs ++ [0]) := by
  obtain ⟨_,_,_,a,buf,lo,len,hi⟩ := siteBounds (env:=env) live site
  obtain ⟨pre,split⟩ := suffix.trans r.suffix
  have eq : Statement.code r.origin = packed pre ++ packed xs := by
    rw [Statement.code,←split,List.flatMap_append]
  rw [eq,List.length_append] at len
  rw [eq,List.append_assoc] at buf
  rw [show stop - (packed xs).length = a + (packed pre).length by omega]
  exact ⟨by omega,hi,(bytesAt.append.mp buf).2⟩

theorem siteOf (src : SourceAt w shadow r s loc lines stop) :
    ∃ row, Frames.Site w shadow r s loc lines stop row ∧
      (s.get .X10 = .ofNat 64 row ∨ loc = none ∧ row = 0) := by
  cases src with
  | direct buf => exact ⟨0,.direct buf,.inr ⟨rfl,rfl⟩⟩
  | stored pos base _ _ => exact ⟨_,.stored pos,.inl base⟩

theorem current (site : Frames.Site w shadow r s loc lines stop row) (mem : t.mem = s.mem)
    (record : t.get .X10 = .ofNat 64 row) (line : t.get .X12 = .ofNat 64 (loc.getD 0))
    (kind : t.get .X24 = mode loc) :
    Origin w shadow t loc lines ∧ SourceAt w shadow r t loc lines stop := by
  cases site with
  | direct buf => exact ⟨.direct kind,.direct (buf.same mem)⟩
  | stored pos => exact ⟨.stored pos record kind line,.stored pos record kind line⟩


end GWBasic.Proofs.Text.Control.Stack
