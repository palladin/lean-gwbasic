import GWBasic.Proofs.Text.NumericInput.Reading

/-! An omitted value is integer zero. A stand-alone decimal point is single-precision zero. -/

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Screen (Aligned)
variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value}
open Core
open Entry (Frame get_put get_compared compared compared_eq compared_ge located leading splitGas)
open Entry.Flow.Input (passId passKeep signed atomRegs fieldRegs Field Malformed noneBad)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more nextRegs)
open Kraken.AArch64 (XReg)
variable {s t u : CPU.State} {b : UInt8} {gas last n k : Nat} {pc dst next : Int64}
  {neg : Bool} {rs : List XReg} {field : Field}

open Expression.Temps (Init)

theorem blank (h : Normalized xs) (cur : Cursor last (packed xs) s)
    (init : Init s) (pass : passId s) (flag : s.get .X5 = if neg then 1 else 0) :
    Reading (450 + cost xs) last textpc%L.inputMagnitude s (some (.integer 0,unpack xs)) := by
  have zero : Holds s (.integer 0) := ⟨init.sign,init.width,by rw [init.mantissa];rfl⟩
  obtain ⟨t,path,fr,val⟩ := magnitude pass zero flag
  rw [show signed neg (.integer 0) = .integer 0 by cases neg <;> rfl] at val
  exact .done (by omega) path (fr.weaken (by decide)) rfl h (keep cur fr) val

theorem point (h : Normalized (.char '.'::xs)) (cur : Cursor last (packed (.char '.'::xs)) s)
    (init : Init s) (pass : passId s) (flag : s.get .X5 = if neg then 1 else 0) :
    Reading (450 + cost (.char '.'::xs)) last textpc%L.barePoint s
      (some (signed neg (.single ⟨0⟩), spaces (unpack xs))) := by
  have tail := h.tail (Expression.Number.afterPoint h.aligned)
  let a := s.put .X15 4
  have fa : Frame s a [.X15] := Frame.refl.put (by decide)
  have zero : Holds a (.single ⟨0⟩) := by
    refine ⟨(fa.reg _ (by decide)).trans init.sign, ?_, (fa.reg _ (by decide)).trans init.exponent, ?_⟩
    · simp [a,get_put]; rfl
    · rw [fa.reg _ (by decide),init.mantissa];rfl
  obtain ⟨b,step,fb,here⟩ := advance (dst:=textpc%L.barePoint_8) (b:=46) tail (keep cur fa)
    (textstep%Expression.Number.L.barePoint_4 a)
  have start := extendStep ((Path.step (textstep%Expression.Number.L.barePoint s)).add step)
    (textstep%Expression.Number.L.barePoint_8 b)
  have f : Frame s b atomRegs := (fa.weaken (by decide)).trans (fb.weaken (by decide))
  obtain ⟨t,path,ft,held⟩ := endAtom (passKeep pass f) (zero.frame fb)
    ((f.reg _ (by decide)).trans flag)
  rw [tail.source]
  exact .done (by have := cost_tail (.char '.') xs;omega) (start.add path)
    ((f.weaken (by decide)).trans (ft.weaken (by decide))) rfl tail (keep here ft) held

end GWBasic.Proofs.Text.NumericInput
