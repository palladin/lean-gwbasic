import GWBasic.Proofs.Text.NumericInput.Names

/-! The target list and the answer occupy distinct buffers. They are both above the numeric variable banks, so a scalar write can preserve both cursors. -/

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Screen (Aligned)
variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value}
open Core
open Entry (Frame get_put get_compared compared compared_eq compared_ge located leading splitGas)
open Entry.Flow.Input (passId passKeep signed atomRegs fieldRegs Field Malformed noneBad)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more nextRegs)
open Kraken.AArch64 (XReg)
variable {s t u : CPU.State} {b : UInt8} {gas last n k : Nat} {pc dst next : Int64}
  {neg : Bool} {rs : List XReg} {field : Field}
open Statement (Fragment Rest)
open Expression (Input args rest PointerAt)
open Entry.Flow.Assignment (name)
open Entry.Flow renaming address → positionOf
open Spec (NumericType Request Variable)
variable {r : Fragment} {i : Fin 26} {kind : NumericType} {tail ds : Code}
  {names : List Variable} {req : Request} {stop : Nat}
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {m u' : Kraken.AArch64.MachineState} {reg : XReg}

structure Buffer (last : Nat) (xs : Code) (s : CPU.State) : Prop where
  fits : last < 65536
  lo : 1024 + size xs ≤ last
  bytes : bytesAt s (positionOf last xs) (packed xs ++ [0])

theorem Buffer.same (h : Buffer last xs s) (mem : t.mem = s.mem) : Buffer last xs t :=
  ⟨h.fits,h.lo,h.bytes.same mem⟩

theorem Buffer.read (h : Buffer last xs s) :
    s.read (.ofNat 64 (positionOf last xs)) = head xs := by
  have data := h.bytes
  unfold head
  cases eq : packed xs <;> rw [eq] at data <;> exact (bytesAt.cons.mp data).1

theorem Buffer.ptr (h : Buffer last xs s) (atX : s.get .X4 = .ofNat 64 (positionOf last xs)) :
    PointerAt last (packed xs) s :=
  ⟨h.fits,Nat.le_trans (Nat.le_add_left _ _) h.lo,h.bytes,atX⟩

theorem Buffer.drop (h : Buffer last (.char ','::xs) s) :
    Buffer last xs s ∧ positionOf last (.char ','::xs) + 1 = positionOf last xs := by
  have lo : 1024 + (size xs + 1) ≤ last := h.lo
  have eq : positionOf last (.char ','::xs)+1 = positionOf last xs := by
    change last - (size xs + 1) + 1 = last - size xs
    omega
  refine ⟨⟨h.fits,by omega,?_⟩,eq⟩
  rw [←eq]
  have data : bytesAt s (positionOf last (.char ','::xs)) (44::(packed xs ++ [0])) := h.bytes
  exact (bytesAt.cons.mp data).2

theorem Normalized.buffer (h : Normalized xs) (cur : Cursor stop (packed xs) s)
    (hi : 63240 ≤ stop) : Buffer stop xs s :=
  ⟨cur.fits,by have := h.bound;omega,cur.data⟩

structure PairAt (last stop : Nat) (xs ys : Code) (s : CPU.State) : Prop where
  program : Buffer last xs s
  target : s.get .X3 = .ofNat 64 (positionOf last xs)
  data : Buffer stop ys s
  field : s.get .X4 = .ofNat 64 (positionOf stop ys)
  high : 63240 ≤ stop
  source : Normalized ys

theorem skip (a : Tokens xs) (cur : PointerAt last (packed xs) s)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.skipSpace
      (s.put .X30 dst.toUInt64.toBitVec))) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t, Path (6 + leading (packed xs)*5) pc s dst t ∧
      Frame s t nextRegs ∧ Cursor last (packed (spaces xs)) t := by
  let a' := s.put .X30 dst.toUInt64.toBitVec
  have fa : Frame s a' [.X30] := Frame.refl.put (by decide)
  have link : CPU.returnPC a' .X30 = dst := by unfold CPU.returnPC a';rw [get_put,ite_eq_left rfl]
  obtain ⟨t,ft,ptr,run⟩ := (cur.keep fa).skip 0
  rw [link] at run
  rw [a.bytes] at ptr
  exact ⟨t,((Path.step bl plain).add (Path.ofZero run)).extend (by omega),
    (fa.weaken (by decide)).trans (ft.weaken (by decide)),ptr⟩

end GWBasic.Proofs.Text.NumericInput
