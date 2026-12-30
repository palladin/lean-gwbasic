import GWBasic.Proofs.Text.Expression.Binary.Apply

/-! The recursive parser evaluates the right operand. The machine returns through its pending
frame and continues the precedence loop with the result. -/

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


theorem resume (run : Apply P) (earlier : ∀ i < fuel, More P i)
    (bounds : Bounds st left word a) (scope : Scope st prec) (room : st.room zs)
    (used : Consumed zs ys) (depth : 4 * (args ys).length + 2 ≤ fuel)
    (cont : Parsed P w shadow r loc lines last dst st zs prec pending k) :
    Parsed P w shadow r loc lines last dst (save st left word a op) ys (rank op+1) pending
      (fun e t p => perform .terminal t loc e
        (Spec.Expression.apply op left p.1 >>= fun v => Spec.Expression.more w fuel prec v p.2) k) := by
  intro env xs n s m right gas consumed done top val enough
  rw [budget_save] at enough
  obtain ⟨j,rfl⟩ := splitGas gas 118
  obtain ⟨g,t,u,le,h,lhs,rhs,tag,count,eq⟩ := operands top val bounds done j
  dsimp only
  rw [eq,Action.bind]
  apply run pending _ h lhs rhs tag count (by omega)
  intro env s m v gas after out pay
  obtain ⟨i,rfl⟩ := splitGas fuel 1
  exact earlier i (by omega) pending k scope room (used.trans consumed) after out
    (by have := consumed.shorter;omega) pay trivial cont

theorem pushCase (run : Apply P) : PushCase P := by
  intro fuel sub earlier w shadow env r loc lines last dst st n zs xs ys prec s m v op gas
    pending k scope room first input second symbols h val tag depth enough cont
  let need := 2328135 + st.credit + 32000 + 500000 * (args ys).length + 60
  have lt := second.shorter
  have pay : need + 5 * size xs + 119 ≤ gas := by
    unfold budget at enough
    unfold need;omega
  obtain ⟨g,t,u,le,top,init,eq⟩ := push h val tag room first second input symbols pay
  have next : budget (save st v (s.get .X17) n op) ys + 60 ≤ g := by
    rw [budget_save];unfold budget;unfold need at le;omega
  have lower : 4 * (args ys).length + 2 ≤ fuel := by omega
  rw [eq,following,Action.bind]
  apply sub fuel (Nat.le_refl _) pending _ top init (Binary.scope _ _ _ _ _) lower next
  exact resume run earlier (bounds h val) scope room (first.trans second) lower cont

theorem infixCase (run : Apply P) : InfixCase P := enter (pushCase run)

end Binary

end GWBasic.Proofs.Text.Expression
