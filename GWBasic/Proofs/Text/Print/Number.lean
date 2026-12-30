import GWBasic.Proofs.Text.Print.Magnitude

/-! A numeric item reserves one sign cell, the magnitude and a trailing space. Integer, single and double values return to the same loop. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Control.Path (exec more)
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
variable {steps : List Nat} {raw tail : Code} {trailing : Bool} {v : Value}

open Entry (Scratch get_compared)
open Entry.Scan.Extended hiding exec more
open Entry.Packed (Holds signWord)
open Entry.Display (Printable)
open Expression (Path Stack)
open Spec.MBF (Precision unpack render)


theorem numberBody (h : At n textpc%L.padding_8 s m)
    (sg : s.get .X23 = signWord v.negative) (ready : Ready s v.magnitudeText) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t digitRegs ∧ At n textpc%L.itemEnd t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+164) (.running none m) = output (rendered v.text.toList)
        (Console.cycle .terminal g (.running none u)) := by
  obtain ⟨k,a,le,path,fr⟩ := sign sg
  obtain ⟨j,fuel⟩ := splitGas (gas+164) k
  obtain ⟨b,hb,kb,eb⟩ := emitted h.rep path j
  obtain ⟨l,rfl⟩ := splitGas j 154
  obtain ⟨i,c,d,lo,fc,hc,kd,ed⟩ := magnitude (n:=n) ⟨hb,h.area.upper kb⟩ (ready.keep fr) l
  obtain ⟨g,rfl⟩ := splitGas i 4
  obtain ⟨t,run,ft⟩ := finalSpace c
  obtain ⟨u,last,ku,eu⟩ := emitted hc.rep run g
  refine ⟨g,t,u,by omega,((fr.weaken (by decide)).trans fc).trans (ft.weaken (by decide)),
    ⟨last,hc.area.upper ku⟩,kb.trans (kd.trans ku),?_⟩
  rw [fuel,eb,ed,eu,textOutput ready,Value.text,Entry.encoded_append,Entry.encoded_append,
    outputAppend,outputAppend]
  rfl

theorem numbers : Numbers := by
  intro w env shadow r loc lines stop n xs s m v h val gas
  obtain ⟨a,path,fr,ready,len⟩ := prepare val
  obtain ⟨j,b,lo,hb,kb,eb⟩ := h.machine.walk path (gas+5521)
  have current := preserved h (fr.weaken (by decide) (by decide)) hb kb
  have cfg := Terminal.widthOf h.active.saved.persistent
  obtain ⟨i,rfl⟩ := splitGas j 28
  obtain ⟨l,c,d,le,fc,hc,atCol,kd,ed⟩ := beginItem hb (cfg.keep kb)
    current.active.column len env.bound (by rw [cells];have := ready.length;omega)
    (dst:=textpc%L.padding_8) (textstep%L.padding_4 _) i
  obtain ⟨k,rfl⟩ := splitGas l 164
  have sg := (fc.reg .X23 (by decide)).trans ((fr.reg _ (by decide)).trans val.1)
  obtain ⟨g,t,u,low,ft,last,ku,eu⟩ := numberBody (v:=v) hc sg (ready.keep fc) k
  have all : Frame a t (.X13 :: digitRegs) := (fc.weaken (by decide)).trans (ft.weaken (by decide))
  have final := current.update all last (kd.trans ku) _ (bounded (Width.range cfg) env.bound)
    ((ft.reg _ (by decide)).trans atCol)
  exact ⟨g,t,u,by omega,final,by rw [eb,ed,eu]⟩

end GWBasic.Proofs.Text.Print
