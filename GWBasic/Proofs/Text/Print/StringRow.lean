import GWBasic.Proofs.Text.Print.String

/-! A zero-length string skips the display loop. Other strings skip the length byte and write precisely the reserved item. -/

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


private theorem stringBody (h : At n textpc%L.printText_12 s m)
    (slot : StringAt m.data p x) (ptr : s.get .X17 = address p) (len : s.get .X6 = .ofNat 64 x.length)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t byteRegs ∧ At n textpc%L.itemEnd t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+8168) (.running none m) = output (rendered x.toList)
        (Console.cycle .terminal g (.running none u)) := by
  obtain ⟨b,hb,kb,eb⟩ := h.step (textstep%L.printText_12 _) (gas+8167)
  have short : x.toList.length < 256 := by rw [String.length_toList];exact slot.short
  have count : s.get .X6 = .ofNat 64 x.toList.length := by rw [String.length_toList];exact len
  rw [count] at hb
  by_cases empty : x.toList = []
  · rw [ite_eq_left ((testLength short).mpr empty)] at hb
    refine ⟨gas+8167,s,b,by omega,.refl,hb,kb,?_⟩
    rw [eb,empty,show rendered [] = [] by decide +kernel]
    exact (show ∀ z : Cycle State, z = output [] z from fun _ => rfl) _
  rw [ite_eq_right (mt (testLength short).mp empty)] at hb
  let a := s.put .X17 (s.get .X17+1)
  have fr : Frame s a byteRegs := Frame.refl.put (by decide)
  obtain ⟨c,hc,kc,ec⟩ := hb.step (textstep%L.printText_16 _) (gas+8166)
  have buf : Buffer c.data (a.get .X17) x.toList := by
    rw [show a.get .X17 = address p+1 by simp [a,get_put,ptr]]
    exact buffer (slot.keep (kb.trans kc))
  obtain ⟨j,fit⟩ := splitGas (gas+8166) (32*x.toList.length+4)
  obtain ⟨g,t,d,low,ft,last,kd,ed⟩ := displayCall hc buf (by simp [get_put,count])
    short (dst:=textpc%L.printText_24) (textstep%L.printText_20 _) j
  obtain ⟨k,rfl⟩ := splitGas g 1
  obtain ⟨u,after,ku,eu⟩ := last.step (textstep%L.printText_24 _) k
  refine ⟨k,t,u,by omega,fr.trans ft,after,kb.trans (kc.trans (kd.trans ku)),?_⟩
  rw [eb,ec,fit,ed,eu]

abbrev itemRegs : List XReg := [.X0,.X6,.X13,.X17,.X20,.X22,.X28,.X30]

def moved (env : Runtime) (cols len : Nat) (range : cols = 40 ∨ cols = 80) :=
  env.move (afterRow cols env.column len) (bounded range env.bound)

theorem printText (h : Focus w env shadow r loc lines stop n xs textpc%L.printText s m)
    (tag : s.get .X15 = 1) (slot : StringAt m.data (s.get .X17) x) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Focus w
      (moved env env.width x.length (Width.range (Terminal.widthOf h.active.saved.persistent)))
      shadow r loc lines stop n xs textpc%L.itemEnd t u ∧
      Console.cycle .terminal (gas+8203) (.running none m) = output (beforeRow env.width env.column x.length)
        (output (rendered x.toList) (Console.cycle .terminal g (.running none u))) := by
  obtain ⟨a,b,fr,ha,ptr,len,kb,eb⟩ := stringLength h (reg:=.X6) (dst:=textpc%L.printText_4)
    (textstep%L.printText _) tag slot (gas+8196)
  have cfg := Terminal.widthOf h.active.saved.persistent
  obtain ⟨j,c,d,le,fc,hc,atCol,kd,ed⟩ := beginItem ha (cfg.keep kb)
    ((fr.reg _ (by decide)).trans h.active.column) len env.bound (by have := slot.short;omega)
    (dst:=textpc%L.printText_12) (textstep%L.printText_8 _) (gas+8168)
  obtain ⟨i,rfl⟩ := splitGas j 8168
  obtain ⟨g,t,u,low,ft,last,ku,eu⟩ := stringBody hc (slot.keep (kb.trans kd))
    ((fc.reg _ (by decide)).trans ptr) ((fc.reg _ (by decide)).trans len) i
  have all : Frame s t itemRegs := (fr.weaken (by decide)).trans
    ((fc.weaken (by decide)).trans (ft.weaken (by decide)))
  have final := h.update all last (kb.trans (kd.trans ku)) _ (bounded (Width.range cfg) env.bound)
    ((ft.reg _ (by decide)).trans atCol)
  exact ⟨g,t,u,by omega,final,by rw [eb,ed,eu]⟩

end GWBasic.Proofs.Text.Print
