import GWBasic.Proofs.Text.Terminal.Ready
import GWBasic.Proofs.Text.Terminal.Path

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active)
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Spec (Code)
open Statement (Fragment)
open Interactive.Entry.Flow (head)
open Control.Path (exec more)
open Interactive.Entry.Test (Case Checks)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {pc dst : Int64} {loc : Option Nat} {lines : List Spec.Line}
  {gas n i j a last : Nat} {b : UInt8} {p : Word} {xs : Code} {r : Fragment} {P : Invariant}
  {pending : Spec.Pending} {reg : XReg} {vs : Args}

/-! WIDTH changes the persistent text width at X26+424 and resets the column. -/

def setWidth (env : Runtime) (i : Nat) : Runtime := {env with width := i}
def widthStore (d : MachineData) (i : Nat) := High.write d 65960 (.ofNat 64 i)

private theorem widthOther (d : MachineData) (i : Nat) (p : Word) (n : Nat)
    (hi : p.toNat+n ≤ 262144) (apart : 65968 ≤ p.toNat ∨ p.toNat+n ≤ 65960) :
    Mem.loadBytes (widthStore d i).dmem p n = Mem.loadBytes d.dmem p n :=
  High.other d _ n (by decide) (by omega) apart

private theorem widthFields (h : Persistent env d) (ok : i = 40 ∨ i = 80) :
    Persistent (setWidth env i) (widthStore d i) := by
  refine ⟨?_,fun a ha => High.single (h.mapped a ha) _ _,
    ⟨h.guest.length,h.guest.unique,(widthOther _ _ _ _ (by decide) (by decide)).trans h.guest.count,?_⟩,
    .inr ⟨ok,High.read ..⟩,(widthOther _ _ _ _ (by decide) (by decide)).trans h.bar⟩
  · unfold Zero.Mapped
    rw [widthOther _ _ _ _ (by decide) (by decide)]
    exact h.scratch
  · obtain ⟨xs,perm,slots⟩ := h.guest.slots
    have le := h.guest.length
    rw [perm.length_eq] at le
    refine ⟨xs,perm,fun j hj => ⟨(slots j hj).1,?_⟩⟩
    rw [widthOther _ _ _ _ (by rw [BitVec.toNat_ofNat];omega) (by rw [BitVec.toNat_ofNat];omega),
      widthOther _ _ _ _ (by rw [BitVec.toNat_ofNat];omega) (by rw [BitVec.toNat_ofNat];omega)]
    exact (slots j hj).2

theorem resize (h : Active w env shadow loc lines textpc%L.widthValid s m)
    (arg : s.get .X3 = .ofNat 64 i) (ok : i = 40 ∨ i = 80) (gas : Nat) :
    ∃ b, Active w (setWidth env i) shadow loc lines textpc%L.widthValid_4 s b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have rep := h.here.rep
  have data : CPU.DataRep s (widthStore m.data i) :=
    High.data (rep.state.data.pc s.pc) _ (by decide) (by decide)
  have old := h.saved.persistent
  have mapped : Zero.Mapped m.data 65960 := by
    rcases old.width with a|a <;> exact ⟨_,a.2⟩
  have step := rawStore (pc:=textpc%L.widthValid) (off:=424) (reg:=.X3) h.here.base
    (by decide) ((rep.state.data.vars .X3).trans arg) mapped
  have after := Zero.represents (dst:=textpc%L.widthValid_4) rep data rfl (by decide +kernel)
  have vars := h.saved.variables
  refine ⟨⟨widthStore m.data i,textpc%L.widthValid_4⟩,⟨⟨⟨h.saved.table,h.saved.cells,h.saved.fits,widthFields old ok,
      ⟨(widthOther _ _ _ _ (by decide) (by decide)).trans vars.head,
        (widthOther _ _ _ _ (by decide) (by decide)).trans vars.segment,
        vars.types,vars.bindings,vars.segmentBound,vars.unique⟩⟩,h.stored,h.limit,
    after,h.here.base,h.here.stack,
    (widthOther _ _ _ _ (by decide) (by decide)).trans h.here.slot,
    fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩,h.origin,h.column,h.frames⟩,
    Zero.internal gas rep step (by decide +kernel) (by exact nofun)⟩

/-! The text page accepts SCREEN 0. WIDTH accepts 40 or 80 and starts a fresh row. -/

variable {rs : List XReg}

def modeResult (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (vs : Args) :=
  if field vs 0 = some 0 then success w env pending loc lines xs else failure w env pending loc

theorem mode (h : Ending w env shadow r loc lines last xs textpc%L.screenReady_40 s m)
    (buf : Loaded s vs) (enough : 1400002 ≤ gas) :
    Matches (Related P) (modeResult w env pending loc lines xs vs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 2
  obtain ⟨a,active,path⟩ := h.active.branch true .X3 "illegal" textpc%L.illegal (g+1)
  have cond : (s.get .X3 == 0) = true ↔ field vs 0 = some 0 := by
    erw [buf.first,word_eq (j:=0) (buf.small 0).le (by decide)]
    cases field vs 0 <;> simp [code]
  change Active w env shadow loc lines (if (s.get .X3 != 0) then textpc%L.illegal
    else textpc%L.screenReady_44) s a at active
  rw [modeResult,path]
  split <;> rename_i eq
  · rw [ite_eq_right (by rw [bne,cond.mpr eq];decide)] at active
    obtain ⟨b,ok,run⟩ := (h.move (rs:=[]) .refl active).step (rs:=[]) .refl
      (textstep%L.screenReady_44 _) g
    rw [run]
    exact ok.resume (by omega)
  · rw [ite_eq_left (by rw [bne,Bool.not_eq_true']; exact Bool.eq_false_iff.mpr (mt cond.mp eq))] at active
    exact (h.move (rs:=[]) .refl active).illegal (by omega)

def widthResult (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (vs : Args) :=
  let width := (field vs 0).getD 0
  if width = 40 ∨ width = 80 then
    success w (setWidth env width).reset pending loc lines xs
  else failure w env pending loc

private def widths : List Case :=
  [⟨.eq,40,textpc%L.widthValid⟩,⟨.ne,80,textpc%L.illegal⟩]

private theorem checks : Checks exec .X3 textpc%L.widthValid textpc%L.widthCommand widths := by
  text_chain L.widthCommand to L.widthValid

private theorem choose (buf : Loaded s vs) :
    Interactive.Entry.Test.select textpc%L.widthValid (s.get .X3) widths =
      if (field vs 0).getD 0 = 40 ∨ (field vs 0).getD 0 = 80
      then textpc%L.widthValid else textpc%L.illegal := by
  have a : (s.get .X3 == 40) = true ↔ (field vs 0).getD 0 = 40 := by
    erw [buf.first,word_eq (j:=40) (buf.small 0).le (by decide)]
    cases field vs 0 <;> simp [code]
  have b : (s.get .X3 == 80) = true ↔ (field vs 0).getD 0 = 80 := by
    erw [buf.first,word_eq (j:=80) (buf.small 0).le (by decide)]
    cases field vs 0 <;> simp [code]
  have formula (x y : Bool) : (if x then (textpc%L.widthValid : Int64)
      else if !y then textpc%L.illegal else textpc%L.widthValid) =
      if x = true ∨ y = true then textpc%L.widthValid else textpc%L.illegal := by
    cases x <;> cases y <;> decide
  simp only [←a,←b]
  exact formula (s.get .X3 == 40) (s.get .X3 == 80)

theorem width (h : Ending w env shadow r loc lines last xs textpc%L.widthCommand s m)
    (buf : Loaded s vs) (enough : 1400007 ≤ gas) :
    Matches (Related P) (widthResult w env pending loc lines xs vs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 4
  obtain ⟨j,t,u,le,fr,next,eq⟩ := h.test checks g
  rw [choose buf] at next
  rw [show widths.length * 2 = 4 from rfl] at eq
  rw [eq,widthResult]
  dsimp only
  split <;> rename_i ok
  · rw [ite_eq_left ok] at next
    have arg : t.get .X3 = .ofNat 64 ((field vs 0).getD 0) := by
      rw [fr.reg _ (by decide),buf.first]
      cases hx : field vs 0 with
      | none => simp [hx] at ok
      | some => rfl
    obtain ⟨k,rfl⟩ := splitGas j 3
    obtain ⟨b,active,store⟩ := resize next.active arg ok (k+2)
    obtain ⟨c,reset,move⟩ := (next.move (rs:=[]) .refl active).column
      (Frame.refl.put (by decide)) (textstep%L.widthValid_4 _) 0 (by decide)
      (by simp [get_put]) (k+1)
    obtain ⟨d,final,jump⟩ := reset.step (rs:=[]) .refl (textstep%L.widthValid_8 _) k
    rw [store,move,jump]
    exact final.resume (by omega)
  · rw [ite_eq_right ok] at next
    exact next.illegal (by omega)

end GWBasic.Proofs.Text.Terminal
