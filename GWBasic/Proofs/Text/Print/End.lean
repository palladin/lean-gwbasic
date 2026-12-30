import GWBasic.Proofs.Text.Print.Cost

/-! At the right margin PRINT writes two line breaks. Other columns receive a single line break. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Entry.Extended.Diagnostic (Message exec more)
open Entry (get_compared)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg}
open Expression.Temps (At)
open High (HasByte)

variable {d e : MachineData} {p q : Word} {cs ds : List Char} {c : Char} {x : String}
open Spec.Session (perform)
open Terminal (Width)
variable {cols col len : Nat} {loc : Option Nat} {k : Action.Done Unit}
open Expression (StringAt address)
open Evaluation (Focus)
open Spec (Code Datum Value)
open Statement (Fragment)
variable {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line}
  {stop : Nat} {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
open Entry.Flow (head packed size)
open Expression (args rest budget Input Success Top Consumed)
open Expression.Temps (skipCost)
open Spec (spaces)
open Spec.Session (lift)
variable {steps : List Nat} {raw tail : Code} {trailing : Bool} {v : Datum}


verify_text L.printEol .. L.printEol
verify_text L.textEol .. L.textEol_16
verify_text L.endPrint .. L.endPrint_4

abbrev lineRegs : List XReg := [.X0,.X13,.X28,.X30]

def breaks (cols col : Nat) : List UInt8 :=
  if col = cols then [13,10,13,10] else [13,10]

theorem lineEnd {env : Spec.Environment} (st : Spec.State) :
    perform .terminal st loc env (Spec.Text.endPrint cols) k =
      output (breaks cols st.column) (k env {st with column:=0} ()) := by
  rw [Spec.Text.endPrint,Action.bind,column]
  simp only [beq_iff_eq,breaks]
  split <;> simp only [Action.bind,Action.write,Action.setColumn] <;> rfl

private theorem crlf (s : CPU.State) :
    ∃ t, Frame s t lineRegs ∧ t.get .X13 = 0 ∧
      exec 11 textpc%L.endPrint s = output [13,10] (exec 0 textpc%L.afterStatement t) := by
  let a := s.put .X30 textpc%L.endPrint_4
  obtain ⟨t,run,fr,zero⟩ := Entry.Display.Extended.newline a 1
  have link : CPU.returnPC a .X30 = textpc%L.endPrint_4 := by simp [a,CPU.returnPC,get_put];rfl
  rw [link,more (textstep%L.endPrint_4 _)] at run
  exact ⟨t,(Frame.refl.put (by decide)).trans fr,zero,(more (textstep%L.endPrint s)).trans run⟩

theorem emitBreaks (width : s.get .X22 = .ofNat 64 cols) (pos : s.get .X13 = .ofNat 64 col)
    (bound : col ≤ 80) (range : cols = 40 ∨ cols = 80) :
    ∃ k t, k ≤ 24 ∧ Frame s t lineRegs ∧ t.get .X13 = 0 ∧
      exec k textpc%L.textEol_4 s = output (breaks cols col) (exec 0 textpc%L.afterStatement t) := by
  let a := compared s .X13 (s.get .X22)
  have cmp : (!a.equal) = true ↔ col ≠ cols := by
    simp only [a,compared_eq,pos,width,Bool.not_eq_true',beq_eq_false_iff_ne]
    exact not_congr (Entry.Store.ofNat_eq (by omega) (by omega))
  by_cases eq : col = cols
  · let b := a.put .X30 textpc%L.textEol_16
    obtain ⟨t,run,fr,_⟩ := Entry.Display.Extended.newline b 12
    have link : CPU.returnPC b .X30 = textpc%L.textEol_16 := by simp [b,CPU.returnPC,get_put];rfl
    obtain ⟨y,fy,last,rest⟩ := crlf t
    rw [link,more (textstep%L.textEol_16 _),rest] at run
    refine ⟨24,y,by decide,((Frame.refl.cmp.put (by decide)).trans fr).trans fy,last,?_⟩
    rw [more (textstep%L.textEol_4 _),BitVec.shiftLeft_zero,more (textstep%L.textEol_8 a),
      ite_eq_right (mt cmp.mp (fun ne => ne eq)),more (textstep%L.textEol_12 _),breaks,ite_eq_left eq]
    exact run
  obtain ⟨t,fr,last,run⟩ := crlf a
  refine ⟨13,t,by decide,Frame.refl.cmp.trans fr,last,?_⟩
  rw [more (textstep%L.textEol_4 _),BitVec.shiftLeft_zero,more (textstep%L.textEol_8 a),
    ite_eq_left (cmp.mpr eq),breaks,ite_eq_right eq,run]


theorem printed (h : Focus w env shadow r loc lines stop n xs textpc%L.printEol s m)
    (enough : 2000036 ≤ gas)
    (cont : ∀ {t u j}, Focus w env.reset shadow r loc lines stop n xs textpc%L.afterStatement t u →
      2000006 ≤ j → Matches (Related P) (k env (env.reset.state w pending) ())
        (Console.cycle .terminal j (.running none u))) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Text.endPrint env.width) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 6
  obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.printEol _) (j+5)
  have cfg := Terminal.widthOf h.active.saved.persistent
  obtain ⟨g,b,c,le,rep,fr,width,kc,ec⟩ := Terminal.widthCall ha.rep (ka.base.trans h.active.here.base)
    (cfg.keep ka) (dst:=textpc%L.textEol_4) (textstep%L.textEol _) j
  obtain ⟨i,t,cost,ft,zero,run⟩ := emitBreaks width ((fr.reg _ (by decide)).trans h.active.column)
    env.bound (Width.range cfg)
  obtain ⟨l,rfl⟩ := splitGas g i
  obtain ⟨u,last,ku,eu⟩ := emitted rep run l
  have kept := ka.trans (kc.trans ku)
  have all : Frame s t [.X0,.X13,.X22,.X28,.X30] := (fr.weaken (by decide)).trans (ft.weaken (by decide))
  rw [ea,ec,eu,lineEnd]
  exact Entry.output_match _ (cont (h.update all ⟨last,h.machine.area.upper kept⟩ kept 0 (Nat.zero_le _) zero)
    (by omega))

theorem after (h : Focus w env shadow r loc lines stop n xs textpc%L.afterStatement s m)
    (done : args xs = []) (enough : 2000006 ≤ gas) :
    Matches (Related P) (Evaluation.resume loc lines (rest xs) env (env.state w pending) ())
      (Console.cycle .terminal gas (.running none m)) := by
  have finish := Evaluation.finishStatement (P:=P) h.ok h.input.toTail h.input.aligned h.source
    h.active h.cursor pending enough
  rw [done] at finish
  exact finish

end GWBasic.Proofs.Text.Print
