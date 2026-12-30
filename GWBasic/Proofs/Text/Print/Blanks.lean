import GWBasic.Proofs.Text.Print.StringRow

/-! SPC writes the requested number of spaces and leaves the cursor on the same row unless reserving the item caused a wrap. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Entry.Extended.Diagnostic (Message exec more region)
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


verify_text L.printSpaces .. L.printSpaces_44
verify_text L.spaceByte_8 .. L.spaceByte_16

theorem blanks (k : Nat) :
    encoded (String.ofList (List.replicate k ' ')) = List.replicate k 32 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,←List.singleton_append,String.ofList_append,Entry.encoded_append,ih]
    rfl

theorem renderedSpaces (k : Nat) :
    rendered (List.replicate k ' ') = List.replicate k 32 := by
  rw [rendered,List.map_replicate,show displayChar ' ' = ' ' from rfl,blanks]

private theorem space : Message textpc%L.spaceByte textpc%L.spaceByte_8 [32] := by emit_text_bytes

private def spacesAt (len : Nat) : Int64 :=
  if len = 0 then textpc%L.spaceByte_16 else textpc%L.spaceByte

private theorem loop (value : s.get .X6 = .ofNat 64 len) (small : len ≤ 255) :
    ∃ t, Frame s t [.X0,.X6,.X30] ∧ exec (1+5*len) (spacesAt len) s =
      output (List.replicate len 32) (exec 0 textpc%L.nextItem t) := by
  induction len generalizing s with
  | zero =>
    exact ⟨s,.refl,more (textstep%L.spaceByte_16 s) (gas:=0)⟩
  | succ len ih =>
    obtain ⟨a,fr,run⟩ := space s (1+5*len+2)
    let t := a.put .X6 (a.get .X6-1)
    have v : t.get .X6 = .ofNat 64 len := by
      rw [show t.get .X6 = a.get .X6-1 by simp [t,get_put],fr.reg _ (by decide),value,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have test : (t.get .X6 != 0) = true ↔ len ≠ 0 := by
      rw [v,bne_iff_ne];exact not_congr (Entry.Store.ofNat_eq (y:=0) (by omega) (by decide))
    have step : exec (1+5*len+2) textpc%L.spaceByte_8 a = exec (1+5*len) (spacesAt len) t := by
      rw [more (textstep%L.spaceByte_8 _),more (textstep%L.spaceByte_12 t)]
      simp only [test,spacesAt,ne_eq,ite_not]
    obtain ⟨u,last,eq⟩ := ih v (by omega)
    refine ⟨u,((fr.weaken (by decide)).put (by decide)).trans last,?_⟩
    rw [show spacesAt (len+1) = textpc%L.spaceByte by simp [spacesAt],
      show 1+5*(len+1) = 1+5*len+2+3*([32] : List UInt8).length by simp;omega,
      run,step,eq,List.replicate_succ]
    rfl

theorem spacesOut (value : s.get .X6 = .ofNat 64 len) (small : len ≤ 255) :
    ∃ k t, k ≤ 1277 ∧ Frame s t [.X0,.X6,.X30] ∧ exec k textpc%L.printSpaces_44 s =
      output (List.replicate len 32) (exec 0 textpc%L.nextItem t) := by
  have zero : (s.get .X6 == 0) = true ↔ len = 0 := by
    rw [value,beq_iff_eq];exact Entry.Store.ofNat_eq (y:=0) (by omega) (by decide)
  by_cases eq : len = 0
  · refine ⟨1,s,by decide,.refl,?_⟩
    rw [more (textstep%L.printSpaces_44 s),ite_eq_left (zero.mpr eq),eq]
    rfl
  obtain ⟨t,fr,run⟩ := loop value small
  rw [spacesAt,ite_eq_right eq] at run
  exact ⟨1+5*len+1,t,by omega,fr,by rw [more (textstep%L.printSpaces_44 s),ite_eq_right (mt zero.mp eq),run]⟩


theorem spaceRow (h : Focus w env shadow r loc lines stop n xs textpc%L.printSpaces_36 s m)
    (value : s.get .X17 = .ofNat 64 len) (small : len ≤ 255) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Focus w
      (moved env env.width len (Width.range (Terminal.widthOf h.active.saved.persistent)))
      shadow r loc lines stop n xs textpc%L.nextItem t u ∧
      Console.cycle .terminal (gas+1306) (.running none m) = output (beforeRow env.width env.column len)
        (output (List.replicate len 32) (Console.cycle .terminal g (.running none u))) := by
  let a := s.put .X6 (s.get .X17)
  have f : Frame s a itemRegs := Frame.refl.put (by decide)
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.printSpaces_36 _) (gas+1305)
  have cfg := Terminal.widthOf h.active.saved.persistent
  obtain ⟨j,c,d,le,fc,hc,atCol,kd,ed⟩ := beginItem hb (cfg.keep kb)
    (col:=env.column) (len:=len) (by simp [get_put,h.active.column]) (by simp [get_put,value])
    env.bound (by omega) (dst:=textpc%L.printSpaces_44) (textstep%L.printSpaces_40 _) (gas+1277)
  have count : c.get .X6 = .ofNat 64 len := (fc.reg _ (by decide)).trans (by simp [get_put,value])
  obtain ⟨i,t,cost,ft,path⟩ := spacesOut count small
  obtain ⟨g,rfl⟩ := splitGas j i
  obtain ⟨u,last,ku,eu⟩ := emitted hc.rep path g
  have all := f.trans ((fc.weaken (by decide)).trans (ft.weaken (by decide)))
  have final := h.update all ⟨last,hc.area.upper ku⟩ (kb.trans (kd.trans ku)) _
    (bounded (Width.range cfg) env.bound) ((ft.reg _ (by decide)).trans atCol)
  exact ⟨g,t,u,by omega,final,by rw [eb,ed,eu]⟩

end GWBasic.Proofs.Text.Print
