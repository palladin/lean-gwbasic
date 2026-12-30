import GWBasic.Proofs.Text.Expression.Binary.Metadata

/-! Keep the operator character and pending priority live across the
call to writePacked. The width follows immediately after the payload. -/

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


abbrev headerRegs : List XReg := .X30 :: clobbered

theorem header (h : At n textpc%L.priority_8 s m) (val : Returned s m.data v)
    (pos : s.get .X6 = .ofNat 64 i) (fit : i + count v + 3 ≤ 65536) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧
      Writes s t i (payload v (s.get .X17) ++ [(count v).toUInt8]) headerRegs ∧
      t.get .X19 = .ofNat 64 (i + count v) ∧ At n textpc%L.priority_24 t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+84) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let a := (s.put .X19 (s.get .X6)).put .X30 textpc%L.priority_16
  have link : Frame s a [.X19,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have path : exec 2 textpc%L.priority_8 s = exec 0 textpc%L.writePacked a := by
    rw [silent (textstep%L.priority_8 _),silent (textstep%L.priority_12 _)]
  obtain ⟨q,atQ,kq,x⟩ := h.path path (gas+82)
  obtain ⟨j,b,p,lo,wr,ptr,atP,kp,y⟩ := write atQ (val.keep link kq) (i := i)
    (by simp [a,get_put,pos]) (by omega) (by simp [CPU.returnPC,a,get_put];rfl) (gas+2)
  rw [link.reg _ (by decide)] at wr
  have prior : Writes s b i (payload v (s.get .X17)) headerRegs :=
    (wr.weaken (by decide)).before (link.weaken (by decide))
  obtain ⟨g,rfl⟩ := splitGas j 2
  obtain ⟨t,run,app⟩ := widthTag ptr (by omega)
    (show CPU.byte (b.get .X15) = (count v).toUInt8 by rw [prior.reg _ (by decide),width_byte val]) 0
  obtain ⟨u,last,ku,z⟩ := atP.path run g
  refine ⟨g,t,u,by omega,?_,(app.reg _ (by decide)).trans ptr,last,
    kq.trans (kp.trans ku),(x.trans y).trans z⟩
  apply prior.join
  rw [(sizes v (s.get .X17)).1]
  exact app.weaken (by decide)

end Binary

end GWBasic.Proofs.Text.Expression
