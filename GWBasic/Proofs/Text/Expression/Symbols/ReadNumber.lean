import GWBasic.Proofs.Text.Expression.Symbols.Cell
import GWBasic.Proofs.Text.Expression.Symbols.Default
import GWBasic.Proofs.Text.Expression.Binary.Reload

/-! The numeric path reads the same normalized MBF or integer value as the source variable. -/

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


verify_text L.readVariable .. L.readVariable_16

open Entry.Packed (width)
open Entry.Packed renaming bytes → count

theorem readNumber {v : Spec.Value}
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.readVariable_4 s m)
    (len : s.get .X15 = width v.kind) (pos : s.get .X19 = .ofNat 64 i)
    (fit : i+count v.kind ≤ 65536) (buf : bytesAt s i (valueBytes (storageValue v))) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs textpc%L.atomReady t u ∧
      ValueAt st.floor n t u.data (.num v) ∧
      Console.cycle .terminal (gas+63) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let a := compared s .X15 1
  have fa : Frame s a [] := Frame.refl.cmp
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.readVariable_4 s) (gas+62)
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.readVariable_8 a) (gas+61)
  have no : ¬ a.equal = true := by
    rw [show a = compared s .X15 1 from rfl,compared_eq,beq_iff_eq,len]
    cases v.kind <;> decide
  rw [ite_eq_right no] at hd
  obtain ⟨y,hy,ky,ey⟩ := hd.step (textstep%L.readVariable_12 a) (gas+60)
  obtain ⟨j,t,le,path,fr,_,held⟩ := Entry.Scan.Extended.Packed.readNumber
    (s:=a) (v:=storageValue v) (gas+1) textpc%L.readVariable_16
    (by rw [storageValue_kind];exact fit) (by rw [storageValue_kind,get_compared];exact len)
    ((fa.reg _ (by decide)).trans pos) (buf.same fa.mem)
  obtain ⟨z,hz,kz,ez⟩ := scanned hy path
  obtain ⟨g,rfl⟩ := splitGas j 1
  obtain ⟨u,hu,ku,eu⟩ := hz.step (textstep%L.readVariable_16 _) g
  have frame := (fa.weaken (by decide)).trans fr
  have upper := kb.trans (kd.trans (ky.trans (kz.trans ku)))
  exact ⟨g,t,u,by omega,h.move frame hu upper,⟨.num ((Entry.Conversion.storage v).mp held),fun _ => nofun⟩,
    eb.trans (ed.trans (ey.trans (ez.trans eu)))⟩

end GWBasic.Proofs.Text.Expression.Symbols
