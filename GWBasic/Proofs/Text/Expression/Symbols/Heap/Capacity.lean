import GWBasic.Proofs.Text.Expression.Symbols.Heap.Plan

/-! Prove the unsigned free-space check agrees with the specification’s 60,300 byte limit before any write. -/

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

variable {ctx : Context st dst ret}

variable {dims : List Nat} {ans : Option Nat}

open Spec.Action (resolve allocate)
variable {done : Action.Done (Binding × Nat)}


abbrev commitPC : Int64 := textpc%L.haveTop_16

theorem limit (a : Active w env shadow loc lines pc s m p) : s.get .X11 = .ofNat 64 (floor w) := by
  rw [floor,a.saved.table.used,←program_size]
  exact a.limit

theorem guardPath (pos : s.get .X19 = .ofNat 64 (ceiling env)) (endPos : s.get .X11 = .ofNat 64 (floor w))
    (amt : Amount sym ix s) (lim : Indices ix) (fit : Spec.textUsed w.lines + occupied env.bindings ≤ 60300) :
    ∃ t, Frame s t [.X0,.X19] ∧ (space w env sym ix → t.get .X19 = .ofNat 64 (start (fresh sym ix) env.bindings)) ∧
      Path 4 textpc%L.haveTop s (if space w env sym ix then commitPC else textpc%L.memoryError) t := by
  let z := s.put .X0 (s.get .X19 - (s.get .X11 <<< (0:Nat)))
  have cmp : (compared z .X0 (z.get .X16 <<< (0:Nat))).ge = true ↔ space w env sym ix := by
    have le := (amount sym lim).2
    rw [compared_ge,decide_eq_true_eq,BitVec.shiftLeft_zero]
    unfold z
    rw [get_put,ite_eq_right (by decide : XReg.X0 ≠ .X16),get_put,ite_eq_left rfl,
      BitVec.shiftLeft_zero,amt.bytes,pos,endPos,BitVec.le_def,BitVec.toNat_sub,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,ceiling,floor,space]
    omega
  simp only [z,BitVec.shiftLeft_zero] at cmp
  have p := steps% L.haveTop .. L.haveTop_8 from s
  by_cases ok : space w env sym ix
  case neg =>
    rw [ite_eq_right ok]
    rw [ite_eq_left (by simp;exact Bool.eq_false_iff.mpr (mt cmp.mp ok))] at p
    exact ⟨_,(Frame.refl.put (by decide)).cmp,fun h => False.elim (ok h),p.extend (by decide)⟩
  rw [ite_eq_left ok]
  rw [ite_eq_right (by simp;exact cmp.mpr ok)] at p
  have q := extendStep p (textstep%L.haveTop_12 _)
  refine ⟨_,by keep_registers,?_,q⟩
  intro _
  have top := (below ok).2
  simp [get_put,get_compared,pos,amt.bytes,←top,BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem capacity (h : Top w env shadow r loc lines last target st n xs amountPC s m)
    (q : Query ptr dim sym ix s) (lim : Indices ix) (amt : Amount sym ix s) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last target st n xs
      (if space w env sym ix then commitPC else textpc%L.memoryError) t u ∧
      Query ptr dim sym ix t ∧ Amount sym ix t ∧
      t.get .X22 = .ofNat 64 (Variables.address env.bindings) ∧
      (space w env sym ix → t.get .X19 = .ofNat 64 (start (fresh sym ix) env.bindings)) ∧
      Console.cycle .terminal (gas+8) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have fit := h.active.saved.fits
  obtain ⟨a,ha,ka,ea⟩ := h.machine.assign (readHead h.machine.area.base h.active.saved.variables.head) (gas+7)
  let v := s.put .X22 (.ofNat 64 (Variables.address env.bindings))
  have fv : Frame s v [.X22] := Frame.refl.put (by decide)
  have old : v.get .X22 = .ofNat 64 (Variables.address env.bindings) := by simp [v,get_put]
  obtain ⟨z,fz,pos,pz⟩ := ceilingPath old (by omega)
  have fr : Frame s z [.X0,.X19,.X22] := (fv.weaken (by decide)).trans (fz.weaken (by decide))
  have am : Amount sym ix z := ⟨(fr.reg _ (by decide)).trans amt.bytes,
    (fr.reg _ (by decide)).trans amt.width,(fr.reg _ (by decide)).trans amt.height⟩
  obtain ⟨t,ft,top,pt⟩ := guardPath pos ((fr.reg _ (by decide)).trans (limit h.active)) am lim fit
  obtain ⟨g,u,le,hu,ku,eu⟩ := ha.walk (pz.add pt) gas
  have f := fr.trans (ft.weaken (by decide))
  exact ⟨g,t,u,le,h.move f hu (ka.trans ku),q.keep f,⟨(f.reg _ (by decide)).trans amt.bytes,
    (f.reg _ (by decide)).trans amt.width,(f.reg _ (by decide)).trans amt.height⟩,
    (ft.reg _ (by decide)).trans ((fz.reg _ (by decide)).trans old),top,ea.trans eu⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
