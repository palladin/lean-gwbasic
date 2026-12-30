import GWBasic.Proofs.Text.Expression.Symbols.Heap.Query

/-! A length match bounds both buffers and pays for the entire letter loop. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (contains occupied entries entry chars view)
open ImageIndex (opcode codeSize)
variable {row : Binding} {older rows : List Binding} {x y : Word} {ptr off : Nat}


theorem spelling (h : At n lettersPC s m) (q : Query ptr dim sym ix s) (rec : Record s row older)
    (addr : s.get .X27 = .ofNat 64 (start row older))
    (left : bytesAt s ptr (chars sym.name)) (fit : ptr + sym.name.length ≤ 63600)
    (len : row.name.name.length = sym.name.length) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n (if chars sym.name = chars row.name.name then hit else miss) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+282) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let k := gas + 280 - 7 * (chars sym.name).length
  have lower := rec.fields.1
  have upper := rec.fields.2.1
  have cap := (region rec.fits).2
  have le : gas ≤ k := by unfold k;rw [lengths];omega
  have pay : gas+282 = k+7*(chars sym.name).length+2 := by unfold k;rw [lengths];omega
  let step := k+7*(chars sym.name).length
  obtain ⟨z,hz,kz,ez⟩ := h.step (textstep%L.matchName_12 _) (step+1)
  obtain ⟨b,hb,kb,eb⟩ := hz.step (textstep%L.matchName_16 _) step
  let v := (s.put .X14 (s.get .X27 + 10)).put .X16 0
  have fr : Frame s v changes := by keep_registers
  have cur : At n textpc%L.compareLetter v b := hb
  obtain ⟨g,t,u,low,ft,last',kt,et⟩ := matchBytes (i:=0) (bs:=chars sym.name) (ds:=chars row.name.name)
    (ptr:=ptr) (p:=start row older + 10) cur ((fr.reg _ (by decide)).trans q.name)
    (by simp [v,get_put,addr,BitVec.ofNat_add]) (by simp [v,get_put])
    (by rw [fr.reg _ (by decide),q.length,lengths,Nat.zero_add])
    (by rw [lengths];omega) (by rw [lengths];omega) (by rw [lengths];omega)
    (left.same fr.mem) (rec.name.same fr.mem) (by rw [lengths,lengths,len]) (by rw [lengths];omega) k
  rw [pay]
  exact ⟨g,t,u,Nat.le_trans le low,fr.trans ft,last',kz.trans (kb.trans kt),ez.trans (eb.trans et)⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
