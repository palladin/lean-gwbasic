import GWBasic.Proofs.Text.Expression.PopType
import GWBasic.Proofs.Interactive.Conversion.Negate

/-! The integer -32768 changes width when negated. Use the same
proved MBF conversion for this case in both instruction images. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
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


open Interactive.Entry (Scratch get_write byte_widen)
open Control.Path (exec more nextRegs)
variable {st : Stack} {b : UInt8} {next : Int64}

namespace Stack

open Interactive.Entry.Scan.Extended (region)

def signed (b : UInt8) : Datum → Datum
  | .num x => .num (if b = 45 then x.negate else x)
  | .str text => .str text

theorem negate {x : Spec.Value}
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.negate s m)
    (val : ValueAt st.floor n s m.data (.num x)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs textpc%L.atomReady t u ∧
      ValueAt st.floor n t u.data (.num x.negate) ∧
      Console.cycle .terminal (gas+363) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have held : Holds s x := by cases val.result with | num k => exact k
  obtain ⟨g,t,le,run,fr,ret⟩ := Interactive.Entry.Scan.Extended.Conversion.negate held gas
  have final : region.cut textpc%L.atomEnd = true := by decide +kernel
  obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := region) h.machine.rep
    (run.trans (Block.exit final g t))
  have after : At n textpc%L.atomReady t u := ⟨rep,h.machine.area.upper kept⟩
  exact ⟨g,t,u,le,h.move fr after kept,⟨.num ret,fun _ => nofun⟩,same⟩

theorem sign (h : Top w env shadow r loc lines last dst (st.push b) n xs textpc%L.atomReady s m)
    (val : ValueAt st.floor n s m.data v) (tag : b = 43 ∨ b = 45) (no : head xs ≠ 94) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs textpc%L.atomReady t u ∧
      ValueAt st.floor n t u.data (signed b v) ∧
      Console.cycle .terminal (gas+422) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨i,q,a,hi,before,out,_,x⟩ := popped h val (.sign tag no) (gas+363)
  rcases tag with rfl|rfl
  · have eq : signed 43 v = v := by cases v <;> rfl
    rw [eq]
    exact ⟨i,q,a,by omega,before,out,x⟩
  cases v with
  | str str => exact ⟨i,q,a,by omega,before,out,x⟩
  | num v =>
    obtain ⟨j,rfl⟩ := splitGas i 363
    obtain ⟨g,t,u,le,top,result,y⟩ := negate before out j
    exact ⟨g,t,u,by omega,top,result,x.trans y⟩

end Stack

end GWBasic.Proofs.Text.Expression
