import GWBasic.Proofs.Text.Expression.Symbols.Heap.Candidate

/-! Follow the little-endian link to the next older binding, stopping at null. -/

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


verify_text L.followingName_4 .. L.followingName_4

theorem follow (h : At n miss s m) (rec : Record s row older)
    (pos : s.get .X27 = .ofNat 64 (start row older)) (gas : Nat) :
    ∃ t u, Frame s t [.X19] ∧ At n textpc%L.matchSymbol t u ∧ CPU.PreservesUpper m.data u.data ∧
      t.get .X19 = .ofNat 64 (Variables.address older) ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have limit := (region rec.fits).2
  obtain ⟨z,hz,kz,ez⟩ := load16 h pos .X19 0 (by omega) (smaller older) rec.link (gas+1)
  obtain ⟨u,hu,ku,eu⟩ := hz.step (textstep%L.followingName_4 _) gas
  exact ⟨_,u,Frame.refl.put (by decide),hu,kz.trans ku,by simp [get_put],ez.trans eu⟩

theorem nonzero (rec : Record s row older) :
    (BitVec.ofNat 64 (Variables.address (row::older)) == 0) = false := by
  obtain ⟨lo,hi⟩ := region rec.fits
  change (BitVec.ofNat 64 (start row older) == 0) = false
  rw [beq_eq_false_iff_ne,ne_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat]
  change _ ≠ 0
  omega

abbrev scanRegs : List XReg := [.X0,.X14,.X16,.X19,.X20,.X21,.X27]

theorem inspect (h : Top w env shadow r loc lines last target st n xs textpc%L.matchSymbol s m)
    (q : Query ptr dim sym ix s) (rec : Record s row older) (id : Label r last ptr sym)
    (bounds : Indices ix) (addr : s.get .X19 = .ofNat 64 (start row older)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t scanRegs ∧
      Top w env shadow r loc lines last target st n xs (if keyOf sym ix row then hit else miss) t u ∧
      t.get .X27 = .ofNat 64 (start row older) ∧ t.get .X19 = .ofNat 64 (start row older) ∧
      Console.cycle .terminal (gas+294) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨l,hl,kl,el⟩ := h.machine.step (textstep%L.matchSymbol _) (gas+293)
  rw [addr,show (BitVec.ofNat 64 (start row older) == 0) = false from nonzero rec,ite_eq_right (by decide)] at hl
  obtain ⟨z,hz,kz,ez⟩ := point hl addr (smaller _) (gas+292)
  have f : Frame s (s.put .X27 (.ofNat 64 (start row older))) [.X27] := Frame.refl.put (by decide)
  obtain ⟨buf,_,le,lt⟩ := id.read h.source h.active.toLive
  obtain ⟨g,t,u,low,fr,hu,ku,eu⟩ := candidate hz (q.keep f) (rec.same f.mem) id bounds
    (by simp [get_put]) (buf.same f.mem) (by omega) gas
  have ft : Frame s t scanRegs := (f.weaken (by decide)).trans (fr.weaken (by decide))
  exact ⟨g,t,u,low,ft,h.move ft hu (kl.trans (kz.trans ku)),
    by rw [fr.reg _ (by decide),get_put,ite_eq_left rfl],
    (fr.reg _ (by decide)).trans ((f.reg _ (by decide)).trans addr),el.trans (ez.trans eu)⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
