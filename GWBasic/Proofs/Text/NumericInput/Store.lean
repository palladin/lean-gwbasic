import GWBasic.Proofs.Text.NumericInput.Pass
import GWBasic.Proofs.Text.NumericInput.Conversion
import GWBasic.Proofs.Text.Scalar.Store

/-! After a successful assignment both cursors remain live in the updated workspace. A later assignment may target the same variable again. -/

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
open Statement (Fragment Rest)
open Expression (Input args rest PointerAt)
open Entry.Flow.Assignment (name)
open Entry.Flow renaming address → positionOf
open Spec (NumericType Request Variable)
variable {r : Fragment} {i : Fin 26} {kind : NumericType} {tail ds : Code}
  {names : List Variable} {req : Request} {stop : Nat}
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {m u' : Kraken.AArch64.MachineState} {reg : XReg}
open Entry.Flow.Input (pairRegs)
open Entry.Flow.Input (lastSpec moreSpec missing)
open Control (Active Live SourceAt)
open Entry.Store.Extended (CodeOK)
open Spec.Session (lift)
variable {P : Invariant} {pairs : List (Variable × Value)}
open Entry.Packed (width)
open Entry.Scan.Extended.Conversion (inputSite deliveryRegs callRegs)
open Assignment (bank)
variable {input : Value} {budget : Nat}

verify_text L.writeField .. L.writeField_4

def Continue (P : Invariant) (env : Runtime) (r : Fragment) (req : Request)
    (last stop budget : Nat) (xs ys : Code) (pairs : List (Variable × Value)) : Prop :=
  ∀ {w shadow s m gas}, SourceAt w shadow r s req.resume.line req.resume.following last →
    Active w env.reset shadow req.resume.line req.resume.following textpc%L.fieldEnd s m →
    Buffer last xs s → s.get .X3 = .ofNat 64 (positionOf last xs) →
    Cursor stop (packed ys) s → s.get .X6 = 63996 → budget ≤ gas →
    Matches (Related P) (lift env (Spec.receive.commit .terminal req (state env w req) pairs))
      (Console.cycle .terminal gas (.running none m))

theorem Buffer.updated (h : Buffer last xs s) (update : Scalar.Update s t i kind v) :
    Buffer last xs t := by
  have bound := h.lo
  have endAt := h.fits
  refine ⟨endAt,bound,update.preserve h.bytes ?_ ?_⟩
  · unfold positionOf;omega
  · rw [List.length_append,List.length_singleton]
    change positionOf last xs + (size xs + 1) ≤ 65536
    unfold positionOf;omega

theorem store (src : SourceAt w shadow r s req.resume.line req.resume.following last)
    (a : Active w env.reset shadow req.resume.line req.resume.following textpc%L.writeField s m)
    (buf : Buffer last xs s) (addr : s.get .X3 = .ofNat 64 (positionOf last xs))
    (h : Normalized ys) (cur : Cursor stop (packed ys) s) (hi : 63240 ≤ stop)
    (mode : s.get .X6 = 63996) (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s v)
    (conv : outcome (input.coerceTo kind) = some v)
    (cont : Continue P env r req last stop budget xs ys pairs) (enough : budget+82 ≤ gas) :
    Matches (Related P) (lift env (Spec.receive.commit .terminal req
      (Spec.store (state env w req) (name i kind) v) pairs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 82
  obtain ⟨g,t,u,left,update,active,eq⟩ := Scalar.store (dst:=textpc%L.fieldEnd) a val conv dest
    (textstep%L.writeField _) (textstep%L.writeField_4 _) j
  have data := (h.buffer cur hi).updated update
  have next : Cursor stop (packed ys) t :=
    ⟨cur.fits,cur.size,data.bytes,(update.write.reg _ (by decide)).trans cur.ptr,
      (update.write.reg _ (by decide)).trans cur.head⟩
  rw [eq]
  exact cont (update.source src) active (buf.updated update) ((update.write.reg _ (by decide)).trans addr)
    next ((update.write.reg _ (by decide)).trans mode) (by omega)

end GWBasic.Proofs.Text.NumericInput
