import GWBasic.Proofs.Text.Terminal.Exceptions

/-! A comma advances by one halfword and one input token. Each new field reduces the remaining expression budget and keeps the continuation of the statement. -/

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
open Expression (Consumed Growth trimmed)


theorem advance (ok : CodeOK r.encoded.body) (input : Input r (spaces xs)) (tokens : Tokens xs)
    (src : SourceAt w shadow r s loc lines last)
    (active : Active w env shadow loc lines textpc%L.screenField s m)
    (cur : Cursor last (b :: packed xs) s) (scratch : Count m.data n)
    (buf : Slots m.data key vs) (ptr : s.get .X2 = .ofNat 64 (slot vs.length))
    (cap : n + (args (spaces xs)).length ≤ 255) (gas : Nat) :
    ∃ t u, Reader w env shadow r loc lines last n (spaces xs) key vs vs.length textpc%L.screenField_4 t u ∧
      Console.cycle .terminal (gas+skipCost xs) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have a : At n textpc%L.screenField s m := ⟨active.here.rep,Expression.Temps.Area.live active scratch⟩
  obtain ⟨t,u,fr,last',c,kept,eq⟩ := a.next tokens cur (dst:=textpc%L.screenField_4)
    (textstep%L.screenField _) gas
  exact ⟨t,u,⟨⟨ok,input,src.keep fr,(Kept.upper (n:=n) kept).active fr active last',c,last'.area.count,cap⟩,
    buf.keep (.upper kept),(fr.reg _ (by decide)).trans ptr⟩,eq⟩

def Loop (P : Invariant) (steps : List Nat) : Prop :=
  ∀ {w shadow env r loc lines last n xs key vs s m gas pending k},
    Reader w env shadow r loc lines last n xs key vs vs.length textpc%L.screenField_4 s m →
    vs.length + steps.length = 4 → vs.length ≤ 3 → (vs.length = 0 → args xs ≠ []) →
    Applies key w env.width pending loc lines (rest xs) k → budget {} xs+80 ≤ gas →
    Matches (Related P) (run key w pending loc k steps vs env xs)
      (Console.cycle .terminal gas (.running none m))

theorem comma (ih : Loop P steps)
    (h : Reader w env shadow r loc lines last n xs key vs idx textpc%L.screenNext s m)
    (len : vs.length = idx+1) (fit : idx < 3) (total : vs.length + steps.length = 4)
    (hit : head xs = 44) (end' : Applies key w env.width pending loc lines (rest xs) k)
    (low : budget {} xs ≤ gas+430) :
    Matches (Related P) (after key w loc k steps vs env (env.state w pending) (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ',' :: ts := Control.Path.symbol h.focus.input.toTail.toTokens hit
  obtain ⟨input,ate,first⟩ := h.focus.input.punct (by decide)
  have cost := Expression.Calls.price {} h.focus.input ate
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost ts+2)
  obtain ⟨a,ha,ka,ea⟩ := h.focus.machine.step (textstep%L.screenNext _) (j+skipCost ts+1)
  obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.screenNext_4 _) (j+skipCost ts)
  let t := s.put .X2 (s.get .X2 + 2)
  have fr : Frame s t [.X2] := Frame.refl.put (by decide)
  have ptr : t.get .X2 = .ofNat 64 (slot vs.length) := by
    rw [show slot vs.length = slot idx + 2 by unfold slot;omega,BitVec.ofNat_add]
    simp only [t,get_put,ite_true,h.ptr];rfl
  have high := ka.trans kb
  have hf := h.focus.move fr hb high
  obtain ⟨y,u,next,eq⟩ := advance hf.ok input h.focus.input.toTail.toTokens.tail hf.source hf.active
    (b:=44) hf.cursor hf.counter (h.buf.keep (.upper high)) ptr
    (by have := h.focus.capacity;have := ate.shorter;omega) j
  rw [←Nat.add_assoc j,ea,eb,eq,first,after,←trimmed h.focus.input.toTail.toTokens.tail]
  rw [←ate.next] at end'
  exact ih next total (by omega) (by omega) end' (by omega)

end GWBasic.Proofs.Text.Terminal
