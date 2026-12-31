import GWBasic.Proofs.Text.Terminal.Escapes
import GWBasic.Proofs.Text.Terminal.Optional

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put get_compared splitGas encoded output_match)
open Kraken.AArch64 (MachineState XReg)
open Spec (Code Datum)
open Statement (Fragment)
open Expression (rest)
open Spec.Session (lift)
open Interactive.Entry.Extended.Diagnostic (Message region)
open Interactive.Entry.Display.Extended (unsignedRegs)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {pc dst : Int64} {loc : Option Nat} {lines : List Spec.Line} {gas i j a last : Nat} {b : UInt8}
  {xs : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending} {bs : List UInt8} {reg : XReg}
  {v : Datum} {rs : List XReg} {col row vis : Option Nat}

/-! LOCATE changes cursor visibility only when the third field is present. -/

def cursorText (vis : Option Nat) : String :=
  match vis with
  | none => ""
  | some i => if i == 0 then "\x1b[?25l" else "\x1b[?25h"

theorem visible (h : Ending w env shadow r loc lines last xs textpc%L.visibility s m)
    (small : Small vis) (eq : s.get .X7 = .ofNat 64 (code vis)) (enough : 1400022 ≤ gas) :
    Matches (Related P) (output (encoded (cursorText vis)) (success w env pending loc lines xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional small eq (textstep%L.visibility _)
    (fun t => textstep%L.visibility_4 t) k
  rw [run]
  cases vis with
  | none => exact next.resume (by omega)
  | some i =>
    rw [ite_eq_right (by simp)] at next
    obtain ⟨j,rfl⟩ := splitGas k 1
    obtain ⟨b,write,path⟩ := next.step (rs:=[]) .refl (textstep%L.visibility_8 _) j
    rw [get_compared] at write
    have test := zero (i:=i) (by have := small _ rfl;omega) eq
    obtain ⟨g,rfl⟩ := splitGas j 18
    rw [path,cursorText]
    by_cases v : i = 0
    · rw [ite_eq_left (test.mpr v)] at write
      rw [ite_eq_left (beq_iff_eq.mpr v)]
      obtain ⟨t,c,_,last,actual⟩ := write.literal hideCursor g
      erw [actual]
      exact output_match _ (last.jump (textstep%L.invisible_48 _) (by omega))
    · rw [ite_eq_right (mt test.mp v)] at write
      rw [ite_eq_right (mt beq_iff_eq.mp v)]
      obtain ⟨t,c,_,last,actual⟩ := write.literal showCursor g
      erw [actual]
      exact output_match _ (last.jump (textstep%L.visibility_60 _) (by omega))

/-! A supplied column is one-based. The saved print column counts from zero and survives the cursor visibility sequence. -/

structure Coordinates (s : CPU.State) (row col vis : Option Nat) : Prop where
  rowSmall : Small row
  colSmall : Small col
  visSmall : Small vis
  rowValue : s.get .X3 = .ofNat 64 (code row)
  colValue : s.get .X5 = .ofNat 64 (code col)
  visValue : s.get .X7 = .ofNat 64 (code vis)

theorem Coordinates.keep (buf : Coordinates s row col vis) (fr : Frame s t rs)
    (first : XReg.X3 ∉ rs := by decide) (second : XReg.X5 ∉ rs := by decide)
    (third : XReg.X7 ∉ rs := by decide) : Coordinates t row col vis :=
  ⟨buf.rowSmall,buf.colSmall,buf.visSmall,(fr.reg _ first).trans buf.rowValue,
    (fr.reg _ second).trans buf.colValue,(fr.reg _ third).trans buf.visValue⟩

def validColumn (col : Option Nat) := ∀ j, col = some j → 1 ≤ j ∧ j ≤ 80

def placed (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (col vis : Option Nat) :=
  output (encoded (cursorText vis))
    (lift env (Spec.advance .terminal
      {env.state w pending with column := col.elim env.column (· - 1)} ⟨loc,rest xs,lines⟩))

theorem shape (h : Ending w env shadow r loc lines last xs textpc%L.cursorShape s m)
    (buf : Coordinates s row col vis) (ok : validColumn col) (enough : 1400025 ≤ gas) :
    Matches (Related P) (placed w env pending loc lines xs col vis)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional buf.colSmall buf.colValue (textstep%L.cursorShape _)
    (fun t => textstep%L.cursorShape_4 t) k
  rw [run]
  cases col with
  | none => exact visible next buf.visSmall buf.visValue (by omega)
  | some i =>
    obtain ⟨lo,hi⟩ := ok i rfl
    have value : s.get .X5 = .ofNat 64 i := buf.colValue
    rw [ite_eq_right (by simp)] at next
    obtain ⟨j,rfl⟩ := splitGas k 1
    obtain ⟨b,last,step⟩ := next.column (Frame.refl.put (by decide)) (textstep%L.cursorShape_8 _)
      (i-1) (by omega) (by
        rw [get_put,ite_eq_left rfl,get_compared,value]
        exact BitVec.ofNat_sub_ofNat_of_le _ 1 (by decide) lo) j
    rw [step]
    exact visible last buf.visSmall (by rw [get_put,ite_eq_right (by decide),get_compared];exact buf.visValue)
      (by omega)

/-! Print a cursor parameter with its escape prefix, preserving both the remaining arguments and the statement cursor. -/

variable {moveAt callAt : Int64}

theorem Ending.parameter (h : Ending w env shadow r loc lines last xs pc s m)
    (pre : Message pc moveAt bs) (small : i ≤ 255) (value : s.get reg = .ofNat 64 i)
    (move : ∀ t, Block.atInstruction moveAt t = .ok (.internal,located callAt (t.put .X16 (t.get reg))))
    (call : ∀ t, Block.atInstruction callAt t = .ok (.internal,located textpc%L.unsigned
      (t.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (keep : reg ∉ [XReg.X0,.X30] := by decide)
    (plain : moveAt ≠ ImageIndex.pollPC := by decide +kernel)
    (ordinary : (region.cut callAt || callAt == ImageIndex.pollPC) = false := by decide +kernel) :
    ∃ g t b, gas ≤ g ∧ Frame s t unsignedRegs ∧ Ending w env shadow r loc lines last xs dst t b ∧
      Console.cycle .terminal (gas+78+(0+3*bs.length)) (.running none m) = output bs
        (output (encoded (toString i)) (Console.cycle .terminal g (.running none b))) := by
  obtain ⟨a,u,fr,beginning,prefixOut⟩ := h.literal pre (gas+78)
  have f : Frame a (a.put .X16 (a.get reg)) unsignedRegs := Frame.refl.put (by decide)
  obtain ⟨b,next,eq⟩ := beginning.step f (move a) (gas+77) plain
  have num : (a.put .X16 (a.get reg)).get .X16 = .ofNat 64 i := by
    rw [get_put,ite_eq_left rfl,fr.reg _ keep,value]
  obtain ⟨g,t,c,le,endFrame,done,run⟩ := next.number (by omega) num (call _) gas ordinary
  refine ⟨g,t,c,le,((fr.weaken (by decide)).trans f).trans endFrame,done,?_⟩
  rw [prefixOut,eq,run]

theorem closeAt (h : Ending w env shadow r loc lines last xs pc s m)
    (buf : Coordinates s row col vis) (ok : validColumn col)
    (msg : Message pc dst bs) (jump : ∀ t, Block.atInstruction dst t =
      .ok (.internal,located textpc%L.cursorShape t))
    (enough : 1400026+3*bs.length ≤ gas) (plain : dst ≠ ImageIndex.pollPC := by decide +kernel) :
    Matches (Related P) (output bs (placed w env pending loc lines xs col vis))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas (0+3*bs.length)
  obtain ⟨t,a,fr,next,out⟩ := h.literal msg g
  obtain ⟨k,rfl⟩ := splitGas g 1
  obtain ⟨b,last,run⟩ := next.step (rs:=[]) .refl (jump _) k plain
  rw [out,run]
  exact output_match bs (shape last (buf.keep fr) ok (by omega))

end GWBasic.Proofs.Text.Terminal
