import GWBasic.Proofs.Text.Print.Using.Window

/-! The three mask scans all compare the current pointer with the end before reading a byte. A missing first hash is an error, while either digit run can end at the last byte. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}
open Expression.Calls (Space Slot)
open Spec.Text (Field)
variable {fmt : Field}

open ImageIndex (opcode codeSize)
variable {pat : Pattern} {off cols col : Nat} {str : String}

open Entry.Flow (head packed size)
open Entry.Store.Extended (CodeOK)
open Entry.Packed (Holds)
open Statement (Fragment Cursor)
open Expression (Stack args rest budget Input Success Top Consumed)
open Expression.Temps (Kept Count skipCost)
open Spec (Code Datum)
open Spec.Session (perform lift)
open Evaluation (Focus)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {stop : Nat} {xs ys raw tail : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}

variable {mask : String} {ls : List Char}

open High (HasByte)


inductive Scan
  | margin | whole | fraction

def Scan.startPC : Scan → Int64
  | .margin => textpc%L.maskPrefix
  | .whole => textpc%L.fieldHashes_4
  | .fraction => textpc%L.fractionalHashes_4

def Scan.endPC : Scan → Int64
  | .margin => textpc%L.illegal
  | _ => textpc%L.maskEnd

def Scan.next : Scan → Int64
  | .margin => textpc%L.maskPrefix_12
  | .whole => textpc%L.fieldHashes_16
  | .fraction => textpc%L.fractionalHashes_16

variable {kind : Scan}

private theorem cmp (kind : Scan) (s : CPU.State) :
    Block.atInstruction kind.startPC s =
      .ok (.internal,located (kind.startPC+4) (compared s .X5 (s.get .X3))) := by
  cases kind with
  | margin => have h := textstep%L.maskPrefix s;rw [BitVec.shiftLeft_zero] at h;exact h
  | whole => have h := textstep%L.fieldHashes_4 s;rw [BitVec.shiftLeft_zero] at h;exact h
  | fraction => have h := textstep%L.fractionalHashes_4 s;rw [BitVec.shiftLeft_zero] at h;exact h

private theorem je (kind : Scan) (s : CPU.State) :
    Block.atInstruction (kind.startPC+4) s =
      .ok (.internal,located (if s.equal then kind.endPC else kind.startPC+8) s) := by
  cases kind with
  | margin => exact textstep%L.maskPrefix_4 s
  | whole => exact textstep%L.fieldHashes_8 s
  | fraction => exact textstep%L.fractionalHashes_8 s

theorem check (kind : Scan) (h : At n kind.startPC s m) (win : Window s m.data cs) (gas : Nat) :
    ∃ t u, Frame s t [] ∧ At n (if cs = [] then kind.endPC else kind.startPC+8) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := h.step (cmp kind s) (gas+1) (by cases kind <;> decide +kernel)
  obtain ⟨u,last,k,eq⟩ := hb.step (je kind _) gas (by cases kind <;> decide +kernel)
  simp only [win.test] at last
  exact ⟨_,u,Frame.refl.cmp,last,kb.trans k,eb.trans eq⟩

theorem fetch (kind : Scan) (h : At n kind.startPC s m) (win : Window s m.data (c::cs)) (gas : Nat) :
    ∃ t u, Frame s t [.X0] ∧ At n kind.next t u ∧ Window t u.data (c::cs) ∧
      (∀ b : UInt8, t.get .X0 = CPU.widen b ↔ c = Char.ofNat b.toNat) ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,b,fa,ha,kb,eb⟩ := check kind h win (gas+1)
  rw [ite_eq_right (by simp)] at ha
  have buf := win.keep h ha fa kb
  have read : HasByte b.data (CPU.val b.data .X5) c.toNat.toUInt8 := by
    rw [ha.rep.state.data.values];exact buf.buf.head
  have op : opcode (kind.startPC+8) = ⟨.W32,.LDRB XReg.X0 (Block.atReg .X5)⟩ := by cases kind <;> rfl
  obtain ⟨u,last,k,eq⟩ := ha.assign (r:=.X0) (v:=CPU.widen c.toNat.toUInt8) (dst:=kind.startPC+8+4)
    (by rw [op];exact Block.byteLoad _ .X5 read) gas (by decide)
    (by cases kind <;> decide +kernel) (by cases kind <;> decide +kernel) (by rw [op];exact nofun)
  rw [show kind.startPC+8+4 = kind.next by cases kind <;> rfl] at last
  have f : Frame s (a.put .X0 (CPU.widen c.toNat.toUInt8)) [.X0] := (fa.weaken (by decide)).put (by decide)
  refine ⟨_,u,f,last,win.keep h last f (kb.trans k),?_,kb.trans k,eb.trans eq⟩
  intro b
  rw [get_put,ite_eq_left rfl]
  exact byteEq (win.buf.bytes c (by simp))

end GWBasic.Proofs.Text.Print.Using
