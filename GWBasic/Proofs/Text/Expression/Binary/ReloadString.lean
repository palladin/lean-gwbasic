import GWBasic.Proofs.Text.Expression.Binary.ReadTags
import GWBasic.Proofs.Text.ReadNumber

/-! The string case of readPacked reloads a one-byte slot number from the expression stack. -/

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


open Interactive.Entry.Packed (loadRegs)

verify_text L.readPacked .. L.readPacked_4
verify_text L.readPacked_12 .. L.readPacked_16

theorem widenByte (fit : word.toNat < 256) : CPU.widen (CPU.byte word) = word := by
  apply BitVec.eq_of_toNat_eq
  simp [CPU.widen,CPU.byte,Nat.mod_eq_of_lt fit]
  omega

theorem reloadString (h : At n textpc%L.readPacked s m) (code : s.get .X15 = 1)
    (pos : s.get .X19 = .ofNat 64 i) (fit : i < 65536)
    (saved : s.read (.ofNat 64 i) = CPU.byte word) (small : word.toNat < 256) (gas : Nat) :
    ∃ t u, Frame s t loadRegs ∧ t.get .X17 = word ∧ At n (CPU.returnPC s .X30) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let c := compared s .X15 1
  have eq : c.equal = true := by simp [c,compared_eq,code]
  have first := (silent (gas := 1) (textstep%L.readPacked s)).trans
    (silent (gas := 0) (textstep%L.readPacked_4 c))
  rw [eq,ite_eq_right (by decide : (!true) ≠ true)] at first
  obtain ⟨a,atA,ka,x⟩ := h.path first (gas+3)
  obtain ⟨b,atB,kb,y⟩ := lowLoad (off := .X19) (reg := .X17) (i := i) atA pos fit saved (gas+2)
  rw [widenByte small] at atB
  let q := c.put .X17 word
  let t := q.put .X19 (q.get .X19 + 1)
  have run := (silent (gas := 1) (textstep%L.readPacked_12 q)).trans
    (silent (gas := 0) (textstep%L.readPacked_16 t))
  obtain ⟨u,last,k,z⟩ := atB.path run gas
  have fr : Frame s t loadRegs := (Frame.refl.cmp.put (by decide)).put (by decide)
  refine ⟨t,u,fr,by simp [t,q,get_put],?_,ka.trans (kb.trans k),(x.trans y).trans z⟩
  have ret : CPU.returnPC t .X30 = CPU.returnPC s .X30 := by
    unfold CPU.returnPC;rw [fr.reg _ (by decide)]
  rw [ret] at last
  exact last

end Binary

end GWBasic.Proofs.Text.Expression
