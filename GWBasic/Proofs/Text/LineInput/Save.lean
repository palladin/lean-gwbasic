import GWBasic.Proofs.Text.LineInput.Arrival
import GWBasic.Proofs.Text.Frames.Push

/-! Save the return cursor in the reserved input slot. The stack height and every existing loop and subroutine frame remain unchanged. -/

namespace GWBasic.Proofs.Text.LineInput

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
open Interactive.Entry (Writes get_write read_put)
open Expression.Temps (At)
variable {line : List UInt8} {flag : UInt8} {v : CPU.State} {y : MachineState}
open ImageIndex (code poll linked)
open Expression.Symbols
open Interactive.Entry.Flow (packed head size splitArgs split_spaces space_free)
open Expression (args rest budget)
open Evaluation (Focus)
open Spec.Session (perform lift)
open Spec (Symbol Binding)
open Interactive.Entry.Store.Extended (CodeOK)
variable {sym : Symbol} {ix : List Nat} {row : Binding} {pos addr : Nat} {prompt : String}
open Entry.Flow.Assignment (regs)
open Entry (byte_widen)
open Entry.Flow.Stack (savedBytes)
open Entry.Flow renaming address → positionOf
open Answer (Resumed Parked)
open Entry.Flow.Stack.Extended (region saveCursor)
open Control.Stack (siteOf siteBounds buffer origin updateOrigin Kept)
open Entry (encoded output_match)


theorem scratch {rs} (wr : Writes s t i bs rs) (lo : 880 ≤ i) (hi : i+bs.length ≤ 912) :
    Kept 0 s t := by
  refine ⟨?_,?_,?_⟩
  · intro j bytes buf range
    unfold Entry.Flow.Stack.base at range
    exact wr.preserve (by omega) buf (by omega) (by omega)
  · intro j low high
    have byte : bytesAt s j [s.read (.ofNat 64 j)] := bytesAt.cons.mpr ⟨rfl,bytesAt.nil⟩
    exact (bytesAt.cons.mp (wr.preserve (by omega) byte (by simp;omega) (by omega))).1
  · intro j bytes buf range
    unfold Entry.Flow.Stack.base at range
    exact wr.preserve (by omega) buf (by omega) (by omega)

/-- Both INPUT commands save a cursor in the same slot. Numeric INPUT
keeps reading the original statement to locate its first variable. -/
theorem saveAt {call : Int64} (h : Active w env shadow loc lines pc s m)
    (suf : List.IsSuffix xs r.encoded.body) (src : SourceAt w shadow r s loc lines last)
    (cur : Cursor last (packed xs) s)
    (mov : Block.atInstruction pc s = .ok (.internal,located call (s.put .X8 888)))
    (bl : Block.atInstruction call (s.put .X8 888) = .ok (.internal,located textpc%L.saveCursor
      ((s.put .X8 888).put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (cut : region.cut dst = true := by decide +kernel)
    (first : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (second : call ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ Active w env shadow loc lines dst t u ∧
      t.get .X2 = s.get .X2 ∧ SourceAt w shadow r t loc lines last ∧ Cursor last (packed xs) t ∧
      (∃ row, Frames.Site w shadow r t loc lines last row ∧
        bytesAt t 890 (savedBytes (positionOf last xs) row (loc.getD 0))) ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+29) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨row,site,record⟩ := siteOf src
  obtain ⟨sr,sl,zero,_⟩ := siteBounds (env:=env) h.toLive site
  obtain ⟨mode,num⟩ := origin h.origin
  obtain ⟨a,ha,ka,ea⟩ := h.advance (rs:=[.X8]) (Frame.refl.put (by decide)) mov (gas+28) first
  obtain ⟨b,hb,kb,eb⟩ := ha.advance (rs:=[.X30]) (Frame.refl.put (by decide)) bl (gas+27) second
  let q := (s.put .X8 888).put .X30 dst.toUInt64.toBitVec
  have fr : Frame s q [.X8,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have small := Nat.lt_of_le_of_lt (Nat.sub_le last (packed xs).length) cur.fits
  obtain ⟨g,t,left,path,wr,kept⟩ := saveCursor (p:=⟨loc,rest xs,lines⟩) (m:=q) (i:=888)
    (by simp [q,get_put]) (by decide) ((fr.reg _ (by decide)).trans cur.ptr) small
    ((fr.reg _ (by decide)).trans mode) (record.imp_left ((fr.reg _ (by decide)).trans ·))
    (fun l eq => (fr.reg _ (by decide)).trans (num l eq)) sr sl zero.mpr gas
  have ret : CPU.returnPC q .X30 = dst := by simp [CPU.returnPC,q,get_put]
  rw [ret] at path
  obtain ⟨u,rep,high,_,run⟩ := Block.reaches hb.here.rep
    (path.trans (Block.exit cut _ _))
  change Writes q t 890 (savedBytes (positionOf last xs) row (loc.getD 0)) _ at wr
  have len : 890+(savedBytes (positionOf last xs) row (loc.getD 0)).length = 896 := rfl
  have mem := scratch wr (by decide) (by omega)
  have live := mem.live (env:=env) hb.toLive (wr.reg _ (by decide)) (wr.reg _ (by decide)) rep high
  have active : Active w env shadow loc lines dst t u :=
    ⟨live,updateOrigin hb.origin (wr.reg _ (by decide)) kept,(wr.reg _ (by decide)).trans hb.column,
      hb.frames.preserve fun buf window => wr.preserve (by omega) buf (by omega) (by omega)⟩
  have same := Kept.same (i:=0) fr.mem
  have saved := Frames.Keep.site (same.trans mem).frames site
  obtain ⟨_,_,buf⟩ := buffer (env:=env) live saved suf
  refine ⟨g,t,u,left,active,(wr.reg _ (by decide)).trans (fr.reg _ (by decide)),?_,
    ⟨cur.fits,cur.size,buf,(wr.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans cur.ptr),
      (wr.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans cur.head)⟩,
    ⟨row,saved,wr.bytes (by omega)⟩,ka.trans (kb.trans high),ea.trans (eb.trans run)⟩
  have original := src.keep fr
  cases original with
  | direct directMem => exact .direct (mem.frames directMem (.inr ⟨by decide,by
      have := Statement.code_bound r.origin; simp;omega⟩))
  | stored pos base directMode number =>
    obtain ⟨rec,lineNum⟩ := kept (by simp)
    exact .stored pos (rec.trans base) ((wr.reg _ (by decide)).trans directMode) (lineNum.trans number)

verify_text L.lineTarget_20 .. L.lineTarget_24

theorem save (h : Active w env shadow loc lines textpc%L.lineTarget_20 s m)
    (ok : CodeOK r.encoded.body) (input : Input r xs) (src : SourceAt w shadow r s loc lines last)
    (cur : Cursor last (packed xs) s) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Active w env shadow loc lines textpc%L.lineTarget_28 t u ∧
      t.get .X2 = s.get .X2 ∧ Checkpoint w shadow r loc lines last xs t ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+29) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨g,t,u,left,a,two,_,_,saved,high,eq⟩ := saveAt h input.suffix src cur
    (dst:=textpc%L.lineTarget_28) (textstep%L.lineTarget_20 _) (textstep%L.lineTarget_24 _) gas
  exact ⟨g,t,u,left,a,two,⟨ok,input,saved⟩,high,eq⟩

end GWBasic.Proofs.Text.LineInput
