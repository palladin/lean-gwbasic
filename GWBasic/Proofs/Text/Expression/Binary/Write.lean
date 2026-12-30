import GWBasic.Proofs.Text.Expression.Binary.Payload

/-! Execute writePacked and return to the width-byte store. All
changes to low memory are confined to the operand payload. -/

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


verify_text L.writePacked .. L.writePacked_4
verify_text L.writePacked_12 .. L.writePacked_16

theorem stringPayload (h : At n textpc%L.writePacked s m) (code : s.get .X15 = 1)
    (pos : s.get .X19 = .ofNat 64 i) (fit : i < 65536) (gas : Nat) :
    ∃ t u, Writes s t i [CPU.byte (s.get .X17)] clobbered ∧
      t.get .X19 = .ofNat 64 (i+1) ∧ At n (CPU.returnPC s .X30) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let c := compared s .X15 1
  have eq : c.equal = true := by simp [c,compared_eq,code]
  have first := (silent (gas := 1) (textstep%L.writePacked s)).trans
    (silent (gas := 0) (textstep%L.writePacked_4 c))
  rw [eq,ite_eq_right (by decide : (!true) ≠ true)] at first
  obtain ⟨a,atA,ka,x⟩ := h.path first (gas+3)
  obtain ⟨b,atB,kb,y⟩ := lowStore (off := .X19) (reg := .X17) (i := i)
    (b := CPU.byte (s.get .X17)) atA pos fit rfl (gas+2)
  let q := c.write (.ofNat 64 i) (CPU.byte (s.get .X17))
  let t := q.put .X19 (q.get .X19 + 1)
  have run := (silent (gas := 1) (textstep%L.writePacked_12 q)).trans
    (silent (gas := 0) (textstep%L.writePacked_16 t))
  obtain ⟨u,last,k,z⟩ := atB.path run gas
  have wr : Writes s q i [CPU.byte (s.get .X17)] clobbered :=
    (Writes.byte _).before Frame.refl.cmp
  refine ⟨t,u,wr.after (Frame.refl.put (by decide)),?_,?_,ka.trans (kb.trans k),(x.trans y).trans z⟩
  · rw [show t = q.put .X19 (q.get .X19 + 1) from rfl,get_put,ite_eq_left rfl,
      show q.get .X19 = s.get .X19 from rfl,pos,BitVec.ofNat_add];rfl
  · rw [(wr.after (Frame.refl.put (by decide : XReg.X19 ∈ clobbered)) (u := t)).ret] at last
    exact last

theorem write (h : At n textpc%L.writePacked s m) (val : Returned s m.data v)
    (pos : s.get .X19 = .ofNat 64 i) (fit : i + count v ≤ 65536)
    (link : CPU.returnPC s .X30 = textpc%L.priority_16) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Writes s t i (payload v (s.get .X17)) clobbered ∧
      t.get .X19 = .ofNat 64 (i + count v) ∧ At n textpc%L.priority_16 t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+80) (.running none m) = Console.cycle .terminal g (.running none u) := by
  cases val with
  | str tag _ =>
    rw [count] at fit
    obtain ⟨t,u,wr,ptr,last,k,x⟩ := stringPayload h tag pos fit (gas+75)
    rw [link] at last
    exact ⟨gas+75,t,u,by omega,wr,ptr,last,k,x⟩
  | num held =>
    obtain ⟨g,t,le,wr,ptr,run⟩ := Interactive.Entry.Scan.Extended.Packed.writeValue held pos fit gas
    rw [link] at run
    have final : Interactive.Entry.Scan.Extended.region.cut textpc%L.priority_16 = true := by decide +kernel
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := Interactive.Entry.Scan.Extended.region)
      h.rep (run.trans (Block.exit final g t))
    exact ⟨g,t,u,le,wr,ptr,⟨rep,h.area.upper kept⟩,kept,same⟩

end Binary

end GWBasic.Proofs.Text.Expression
