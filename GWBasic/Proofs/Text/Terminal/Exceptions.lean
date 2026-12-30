import GWBasic.Proofs.Text.Terminal.Branches

/-! Bare LOCATE succeeds and bare COLOR fails. After a comma, an absent argument always raises Missing operand. WIDTH treats junk after its first field specially. -/

namespace GWBasic.Proofs.Text.Terminal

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
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)
open Control.Path (exec more reach)
open Interactive.Entry.Test (Case Checks)
open Evaluation (Focus)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Rest delimiter)
open Interactive.Entry (encoded encoded_append output_match)
variable {rs : List XReg} {newEnv : Runtime}
open Spec.Text (colorCode)
open Evaluation (resume)
variable {raw tail : Code} {k : Action.Done Args} {steps : List Nat}
open Expression.Temps (At Kept skipCost)
variable {cs : List Case} {idx : Nat}


def control (key : Setting) (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  perform .terminal (env.state w pending) loc env (Spec.Text.control key.name w (args xs))
    (resume loc lines (rest xs))

private theorem tagTest (t : CPU.State) (key : Setting) (value : Word) :
    (compared (t.put .X0 (.ofNat 64 key.tag)) .X0 value).equal =
    (BitVec.ofNat 64 key.tag == value) := by
  rw [compared_eq,get_put,ite_eq_left rfl]

private theorem isLocate (key : Setting) : (BitVec.ofNat 64 key.tag == 156) = true ↔ key = .locate := by
  cases key <;> decide

private theorem isColor (key : Setting) : (BitVec.ofNat 64 key.tag == 154) = true ↔ key = .color := by
  cases key <;> decide

private theorem isWidth (key : Setting) : (BitVec.ofNat 64 key.tag == 155) = true ↔ key = .width := by
  cases key <;> decide

theorem bare (h : Reader w env shadow r loc lines last n xs key [] 0 textpc%L.screenEmpty s m)
    (empty : args xs = []) (enough : 2000008 ≤ gas) :
    Matches (Related P) (control key w env pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 8
  obtain ⟨t,a,ha,ea⟩ := h.first (by decide) (textstep%L.screenEmpty _)
    (fun t => textstep%L.screenEmpty_4 t) (g+6)
  rw [ite_eq_left rfl] at ha
  have done := (Control.Path.empty ha.focus.input.toTail.toTokens).mp empty
  have end' := Ending.atEnd ha.focus done
  obtain ⟨b,hb,_,eb⟩ := loadWord end'.active .X0 456 ha.buf.command (g+5)
  have f : Frame t (t.put .X0 (.ofNat 64 key.tag)) [.X0] := Frame.refl.put (by decide)
  have start := end'.move f hb
  obtain ⟨c,hc,ec⟩ := start.step (rs:=[]) Frame.refl.cmp (textstep%L.screenEmpty_12 _) (g+4)
  obtain ⟨d,hd,ed⟩ := hc.step (rs:=[]) .refl (textstep%L.screenEmpty_16 _) (g+3)
  rw [ea,eb,ec,ed,control,empty]
  simp only [tagTest,isLocate] at hd
  by_cases locates : key = .locate
  · rw [ite_eq_left locates] at hd
    subst key
    exact hd.resume (pending:=pending) (by omega)
  rw [ite_eq_right locates] at hd
  obtain ⟨y,hy,ey⟩ := hd.step (rs:=[]) Frame.refl.cmp (textstep%L.screenEmpty_20 _) (g+2)
  obtain ⟨z,hz,ez⟩ := hy.step (rs:=[]) .refl (textstep%L.screenEmpty_24 _) (g+1)
  rw [ey,ez]
  simp only [compared_eq,get_compared,get_put,ite_true,isColor] at hz
  by_cases colors : key = .color
  · rw [ite_eq_left colors] at hz
    subst key
    exact hz.illegal (pending:=pending) (by omega)
  rw [ite_eq_right colors] at hz
  obtain ⟨u,last,eu⟩ := hz.step (rs:=[]) .refl (textstep%L.screenEmpty_28 _) g
  rw [eu]
  have miss := last.active.fail Control.Repair.correction (P:=P) .missing pending (gas:=g) (by omega)
  have notKey : (key.name == "KEY") = false := by cases key <;> rfl
  have notLocate : (key.name == "LOCATE") = false := by
    cases key with
    | locate => exact (locates rfl).elim
    | _ => rfl
  have notColor : (key.name == "COLOR") = false := by
    cases key with
    | color => exact (colors rfl).elim
    | _ => rfl
  rw [Spec.Text.control,Action.bind,Action.environment]
  simp only [notKey,notLocate,notColor,Bool.false_eq_true,ite_false,
    show spaces [] = [] from rfl,List.isEmpty_nil,ite_true,Action.bind]
  rw [setup (xs:=[]) rfl,loop,List.range'_succ,List.forIn_cons]
  exact miss

theorem absentField (h : Reader w env shadow r loc lines last n xs key vs idx textpc%L.screenEmpty s m)
    (later : idx ≠ 0) (bound : idx ≤ 3) (enough : 2000002 ≤ gas) :
    Matches (Related P) (failure w env pending loc .missing)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 2
  obtain ⟨t,a,ha,ea⟩ := h.first bound (textstep%L.screenEmpty _) (fun t => textstep%L.screenEmpty_4 t) g
  rw [ite_eq_right later] at ha
  rw [ea]
  exact ha.focus.active.fail Control.Repair.correction .missing pending (by omega)

theorem trailing (h : Reader w env shadow r loc lines last n xs key vs idx textpc%L.screenApply_20 s m)
    (len : vs.length = idx+1) (bound : idx ≤ 3) (enough : 2000006 ≤ gas) :
    Matches (Related P) (failure w env pending loc (invalid key vs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 6
  obtain ⟨t,a,ha,ea⟩ := h.first bound (textstep%L.screenApply_20 _)
    (fun t => textstep%L.screenApply_24 t) (g+4)
  rw [ea,invalid,len]
  by_cases first : idx = 0
  · subst idx
    rw [ite_eq_left rfl] at ha
    obtain ⟨b,hb,_,eb⟩ := loadWord ha.focus.active .X0 456 ha.buf.command (g+3)
    obtain ⟨c,hc,_,ec⟩ := hb.advance (rs:=[]) Frame.refl.cmp (textstep%L.screenApply_32 _) (g+2)
    obtain ⟨d,hd,_,ed⟩ := hc.advance (rs:=[]) .refl (textstep%L.screenApply_36 _) (g+1)
    rw [eb,ec,ed]
    simp only [tagTest,isWidth] at hd
    by_cases widths : key = .width
    · rw [ite_eq_left widths] at hd
      subst key
      exact hd.fail Control.Repair.correction .illegal pending (by omega)
    have other : (key.name == "WIDTH") = false := by
      cases key with
      | width => exact (widths rfl).elim
      | _ => rfl
    rw [ite_eq_right widths] at hd
    rw [other]
    obtain ⟨u,last,_,eu⟩ := hd.advance (rs:=[]) .refl (textstep%L.screenApply_40 _) g
    rw [eu]
    exact last.syntaxError Control.Repair.correction pending (by omega)
  rw [ite_eq_right first] at ha
  rw [beq_eq_false_iff_ne.mpr (by omega : idx+1 ≠ 1),Bool.and_false]
  exact ha.focus.active.syntaxError Control.Repair.correction pending (by omega)

end GWBasic.Proofs.Text.Terminal
