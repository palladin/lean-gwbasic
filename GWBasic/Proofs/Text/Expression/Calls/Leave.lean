import GWBasic.Proofs.Text.Expression.Calls.Prepare
import GWBasic.Proofs.Text.Expression.Nested

/-! When the next token ends an argument, the zero tag makes the pop return through X28. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor)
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

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Calls
open Interactive.Entry (Scratch get_write)
variable {next : Int64} {rs : List XReg}


open Stack (peek pendingPath noPending pop regs)

theorem leavePath (tag : s.get .X8 = CPU.widen 0) (ch : s.get .X1 = CPU.widen (head xs))
    (done : Finished 0 xs) :
    ∃ t, Frame s t regs ∧ Path 39 textpc%L.atomReady_28 s textpc%L.popOperator t := by
  obtain ⟨a,fr,start⟩ := pendingPath tag (by decide)
  rw [ite_eq_right (by decide : ¬(31 ≤ (0 : UInt8).toNat ∧ (0 : UInt8).toNat < 39))] at start
  obtain ⟨t,ft,_,rest⟩ := noPending ((fr.reg _ (by decide)).trans ch)
  rw [ite_eq_left done.all] at rest
  exact ⟨t,(fr.weaken (by decide)).trans ft,start.add rest⟩

theorem leave (h : Top w env shadow r loc lines last dst (st.push 0) n xs textpc%L.atomReady s m)
    (val : ValueAt st.floor n s m.data v) (done : Finished 0 xs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs dst t u ∧
      ValueAt st.floor n t u.data v ∧
      Console.cycle .terminal (gas+54) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,d,top,ret,tag,x⟩ := peek h val (gas+8+39)
  obtain ⟨q,fq,path⟩ := leavePath tag top.cursor.head done
  obtain ⟨k,z,le,atZ,kept,y⟩ := top.machine.walk path (gas+8)
  obtain ⟨g,rfl⟩ := splitGas k 8
  obtain ⟨t,b,out,held,_,eq⟩ := pop (top.move fq atZ kept) (ret.keep fq kept) (g+1)
  rw [ite_eq_left rfl] at out
  obtain ⟨u,last',ku,back⟩ := out.machine.step (textstep%Empty.L.returnNumber t) g
  rw [out.link] at last'
  have fr : Frame t t [] := Frame.refl
  exact ⟨g,t,u,by omega,out.move fr last' ku,held.keep fr ku,((x.trans y).trans eq).trans back⟩

end GWBasic.Proofs.Text.Expression.Calls
