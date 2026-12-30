import GWBasic.Proofs.Text.Expression.Symbols.Choose
import GWBasic.Proofs.Text.Expression.First

/-! Reading a variable reduces to resolving the bindings in the workspace. -/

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

open Interactive.Entry (leading)
variable {ctx : Context st dst ret}

open Temps (skipCost)
open Spec.Expression (indices closing)
variable {ptr : Nat} {done : Action.Done (List Nat × Code)}

open Spec.Action (fetch resolve)
variable {action : Action.Done Datum}

def Variable (P : Invariant) : Prop :=
  ∀ {w shadow env r loc lines last dst st n xs s m gas fuel} (pending : Spec.Pending) (k : Success),
    (∀ i ≤ fuel, Parse P i) →
    Top w env shadow r loc lines last dst st n xs textpc%L.readVariable s m →
    Init s → Primary.kind (head xs) = .variable →
    4 * (args xs).length ≤ fuel → budget st xs ≤ gas →
    Next P w shadow r loc lines last dst st xs pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.primary w (fuel+1) (args xs)) k)
      (Console.cycle .terminal gas (.running none m))

verify_text L.named .. L.named

theorem pay (st : Stack) (h : Input r (source letter cs xs)) (id : Name r letter cs xs) :
    budget st (following xs) + 475008 + scanCost cs xs + 2 ≤ budget st (source letter cs xs) := by
  obtain ⟨_,used,_,le⟩ := suffix id
  have short := used.shorter
  have bytes := used.bytes
  have less := id.used.bytes
  have bound := h.bytes
  have len := h.length
  rw [id.split] at len
  simp only [source,text,spelling,List.length_append,List.length_map,List.length_cons] at len
  have small : leading (packed (after xs)) ≤ size (after xs) := Interactive.Entry.leading_le _
  unfold budget scanCost following
  omega

theorem variableRead (repair : Correction P) (lookup : Resolve P) : Variable P := by
  intro w shadow env r loc lines last dst st n xs s m gas fuel pending k sub h init kind depth enough cont
  have alpha : Defaults.alpha (head xs) :=
    (by decide +kernel : ∀ b : UInt8, Primary.kind b = .variable → Defaults.alpha b) _ kind
  obtain ⟨letter,cs,xs,rfl,id⟩ := scan h.input alpha
  have price := pay st h.input id
  have used := (suffix id).2.1
  have lbl := label (env:=env) h.input id h.cursor.size
  obtain ⟨j,rfl⟩ := splitGas gas (scanCost cs xs+2)
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.readVariable _) (j+scanCost cs xs+1)
  obtain ⟨a,ha,ka,ea⟩ := hb.step (textstep%L.named _) (j+scanCost cs xs)
  let t := (s.put .X30 textpc%L.readVariable_4).put .X3 0
  have fr : Frame s t [.X3,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have top := h.move fr ha (kb.trans ka)
  obtain ⟨ctx,g,z,u,le,ready,mode,width,len,eq⟩ := prepare top id (dim:=false)
    (ret:=textpc%L.readVariable_4) (by simp [t,get_put,flag]) (by simp [t,CPU.returnPC,get_put];rfl) j
  rw [primary id,←Nat.add_assoc j,eb,ea,eq]
  exact choose repair lookup sub ready rfl lbl mode width len
    (by have := h.capacity;have := used.shorter;unfold following;omega) used depth (by omega) cont

end GWBasic.Proofs.Text.Expression.Symbols
