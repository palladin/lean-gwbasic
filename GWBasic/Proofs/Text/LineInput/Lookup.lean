import GWBasic.Proofs.Text.LineInput.Wait

/-! Use the shared assignment lookup, retaining the opening quote pointer through arbitrary target subscripts. Reject a numeric destination before emitting the prompt. -/

namespace GWBasic.Proofs.Text.LineInput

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
open Interactive.Entry (Writes get_write read_put)
open Expression.Temps (At)
variable {line : List UInt8} {flag : UInt8} {v : CPU.State} {y : MachineState}
open ImageIndex (code poll linked)
open Expression.Symbols
open Interactive.Entry.Flow (packed head size splitArgs split_spaces space_free)
open Expression (args rest budget)
open Evaluation (Focus)
open Spec.Session (perform lift)
open Spec (Symbol Binding)
open Interactive.Entry.Store.Extended (CodeOK)
variable {sym : Symbol} {ix : List Nat} {row : Binding} {pos addr : Nat} {prompt : String}
open Entry.Flow.Assignment (regs)
open Entry (byte_widen)
open Entry.Flow.Stack (savedBytes)
open Entry.Flow renaming address → positionOf
open Answer (Resumed Parked)
open Entry.Flow.Stack.Extended (region saveCursor)
open Control.Stack (siteOf siteBounds buffer origin updateOrigin Kept)
open Entry (encoded output_match)
open Expression (Caller)
open Evaluation (focus)
open Statement (normalized handler body Command)
open Record (unpack)
variable {raw tail zs : Code}


verify_text L.lineTarget .. L.lineTarget_12

theorem found (inc : Includes P) (msg : Prompt r last p prompt) :
    Assignment.Found P w shadow r loc lines last textpc%L.lineTarget_8 {two:=some p} pending
      (request loc lines prompt) := by
  intro dst env n xs s m sym ix pos gas h place addr width enough
  unfold budget at enough
  obtain ⟨k,rfl⟩ := splitGas gas 2
  let c := compared s .X15 1
  have fr : Frame s c [] := Frame.refl.cmp
  obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.lineTarget_8 _) (k+1)
  obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.lineTarget_12 c) k
  have test : c.equal = sym.kind.isNone := by
    rw [compared_eq,width]
    cases sym.kind with
    | none => rfl
    | some ty => cases ty <;> rfl
  rw [test] at hb
  rw [ea,eb]
  have next := h.move fr hb (ka.trans kb)
  cases kind : sym.kind with
  | none =>
    rw [kind,ite_eq_right (by decide)] at next
    cases place with
    | bank _ _ _ numeric => exact nomatch kind.symm.trans numeric
    | named array chosen =>
      have ptr : c.get .X2 = p := next.saved.reg p rfl
      rw [←ptr] at msg
      exact beginWait inc (focus next).active next.ok next.input next.source next.cursor next.counter
        ((fr.reg _ (by decide)).trans addr) chosen array kind msg (by omega)
  | some ty =>
    rw [kind,ite_eq_left (by rfl)] at next
    rw [request,kind,ite_eq_right (by simp)]
    exact next.active.fail Control.Repair.correction .typeMismatch pending (by omega)

def resolve (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (prompt : String) (xs : Code) :=
  perform .terminal (env.state w pending) loc env (Spec.Expression.target w (args xs))
    (Assignment.resolveTarget w loc (request loc lines prompt) (rest xs))

theorem lookup (inc : Includes P) (h : Focus w env shadow r loc lines last 0 xs textpc%L.lineTarget s m)
    (msg : Prompt r last (s.get .X2) prompt) (enough : budget {} xs+3 ≤ gas) :
    Matches (Related P) (resolve w env pending loc lines prompt xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 3
  obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.lineTarget _) (k+2)
  obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.lineTarget_4 _) (k+1)
  obtain ⟨c,hc,kc,ec⟩ := hb.step (textstep%L.named _) k
  let t := ((s.put .X6 64000).put .X30 textpc%L.lineTarget_8).put .X3 0
  have fr : Frame s t [.X6,.X30,.X3] := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  have saved : Caller.Live {two:=some (s.get .X2)} env t c.data :=
    ⟨fun x eq => (fr.reg .X2 (by decide)).trans (Option.some.inj eq),by simp⟩
  have top := (h.move fr hc (ka.trans (kb.trans kc))).withCaller (by simp [t,get_put]) saved
  rw [resolve,ea,eb,ec]
  exact Evaluation.lookup top (by simp [t,get_put,flag])
    (by simp [t,CPU.returnPC,get_put];rfl) (by omega) (Assignment.afterNameWith (found inc msg))

end GWBasic.Proofs.Text.LineInput
