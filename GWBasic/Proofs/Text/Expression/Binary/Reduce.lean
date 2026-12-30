import GWBasic.Proofs.Text.Expression.Binary.Payload
import GWBasic.Proofs.Text.Expression.Binary.Order

/-! An operand ends when the next operation has a lower or equal precedence.
The saved priority then selects sumReduce for every type of operand. -/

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

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Binary

open Spec (Op Relation)
open Spec.Expression (infix? Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)
open Interactive.Entry.Flow (head_cons size_cons)
variable {op : Infix} {zs tail : Code} {x y : Token}

open Interactive.Entry (Writes compared compared_eq get_compared get_write byte_widen)
open Control.Path (exec nextRegs)
open Control.Path renaming more → silent
open ImageIndex (opcode codeSize)
variable {i : Nat} {word : Word}

open Interactive.Entry.Packed (width clobbered)
open Interactive.Entry.Packed renaming bytes → byteCount
variable {left right : Datum} {value : Spec.Value}


theorem reduce (h : Top w env shadow r loc lines last dst (save st left word a op) n xs
      textpc%L.atomReady s m)
    (val : ValueAt a n s m.data right) (done : Finished (rank op + 1) xs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst (save st left word a op) n xs
      textpc%L.sumReduce t u ∧ ValueAt a n t u.data right ∧
      Console.cycle .terminal (gas+45) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨q,b,before,ret,tag,x⟩ := Stack.peek h val (gas+38)
  have rg := range op
  obtain ⟨c,fr,start⟩ := Stack.pendingPath tag (by omega)
  rw [ite_eq_left rg] at start
  obtain ⟨t,ft,_,run⟩ := Incoming.decideNext (b := head xs) ((fr.reg _ (by decide)).trans before.cursor.head)
    ((fr.reg _ (by decide)).trans tag)
  rw [weaker (ch := head xs) rg done] at run
  obtain ⟨g,u,le,last,kept,y⟩ := before.machine.walk (start.add run) gas
  have frame := (fr.weaken (by decide)).trans ft
  exact ⟨g,t,u,le,before.move frame last kept,ret.keep frame kept,x.trans y⟩

end Binary

end GWBasic.Proofs.Text.Expression
