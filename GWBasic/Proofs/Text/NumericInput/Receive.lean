import GWBasic.Proofs.Text.NumericInput.Retry

/-! Relate every possible reply to an outstanding INPUT. The machine filters the line, emits scanner warnings and either retries or starts the two passes over the fields. -/

namespace GWBasic.Proofs.Text.NumericInput

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineState XReg)
open ImageIndex (opcode codeSize)
open Entry.Flow.Input (Intact Keeps Filtering normalized normalLine noSpaces)
open Answer (Resumed Parked)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t v : CPU.State}
  {m u y : MachineState} {pc dst : Int64} {gas n i j reserve : Nat}
  {line bs : List UInt8}
open Entry.Flow (packed size head splitArgs)
open Entry.Flow.Stack (savedBytes word)
open Entry.Flow renaming address → positionOf
open Control (SourceAt Tokens Tail)
open Spec (Code Token spaces Request)
open Statement (Fragment Cursor)
open Expression (Input args rest)
open Entry.Store.Extended (CodeOK)
open Spec.Session (lift)
open Entry (encoded output_match)
variable {xs ys zs : Code} {req : Request} {r : Fragment} {loc : Option Nat}
  {lines : List Spec.Line} {last : Nat} {P : Invariant} {pending : Spec.Pending}

open Entry.Reader (chars)
open Spec.Tokenizer (scanLine)

def finish (env : Runtime) (w : Spec.Workspace) (req : Request) (xs : Code) :=
  match Spec.fields req.names xs with
  | none => retry env w req
  | some pairs => Spec.receive.commit .terminal req (state env w req) pairs

def Pass (P : Invariant) : Prop :=
  ∀ {w env shadow r req last xs ys zs s m gas}, RequestAt w shadow r last req xs ys s →
    Data zs s → SourceAt w shadow r s req.resume.line req.resume.following last →
    Active w (Runtime.reset env) shadow req.resume.line req.resume.following textpc%L.inputPass s m →
    s.get .X6 = 63995 → 130000000 ≤ gas →
    Matches (Related P) (lift env (finish env w req (Record.unpack zs)))
      (Console.cycle .terminal gas (.running none m))

theorem receive (env : Runtime) (w : Spec.Workspace) (req : Request) (line : List UInt8) :
    Spec.Session.transition .terminal (context env w req ⟨.ready,line⟩) =
      (match normalized .start line with
       | none => lift env (retry env w req)
       | some bs =>
         let actual := scanLine (chars bs) Spec.textKeywords
         output (warnings actual.2) (lift env (finish env w req actual.1))) := by
  change lift env (Spec.receiveWith Spec.textKeywords .terminal (state env w req) req line) = _
  unfold Spec.receiveWith
  simp only [← show chars line = line.map (Char.ofNat ·.toNat) from rfl,Entry.Flow.Input.normalized_spec]
  cases normalized .start line with
  | none => rfl
  | some bs =>
    let actual := scanLine (chars bs) Spec.textKeywords
    change lift env (Nat.repeat (Spec.emit "Overflow\r\n") actual.2 (finish env w req actual.1)) =
      output (warnings actual.2) (lift env (finish env w req actual.1))
    generalize actual.2 = n
    induction n with
    | zero => rfl
    | succ n ih =>
      change lift env (Spec.emit "Overflow\r\n" (Nat.repeat _ n _)) = _
      rw [lift,Spec.emit,Entry.map_output,warnings_succ,Entry.Flow.output_append]
      exact congrArg (output (encoded "Overflow\r\n")) ih

theorem correct (enter : Enter P) (pass : Pass P) {ctx c} (a : Arrival ctx c u) :
    Matches (Related P) (Spec.Session.transition .terminal ctx)
      (Console.cycle .terminal Console.statementSlice (.running c u)) := by
  cases a with
  | @answer w env shadow r last req xs ys s m y line u h request park ok sent =>
    have len : line.length ≤ 255 := ok.bound
    have enough : 130792000 ≤ Console.statementSlice := by decide
    obtain ⟨j,fuel⟩ := splitGas Console.statementSlice 15
    obtain ⟨t,b,res,first⟩ := Answer.numericAnswer h.toLive park ok sent j
    obtain ⟨g,v,d,left,filter,step⟩ := filterAnswer (env:=env) h.toLive res ok
      (by omega : 130784032+31+27*line.length ≤ j)
    rw [receive,fuel,first,step]
    cases eq : normalized .start line with
    | none =>
      rw [eq] at filter
      cases filter with
      | retry held =>
        exact redo (env:=env) enter held.live (held.frames h.frames) held.zero
          (request.scan held.intact) (by omega)
    | some bs =>
      rw [eq] at filter
      cases filter with
      | scan held row =>
        obtain ⟨k,e,f,code,lo,sc,data,actual,path⟩ := scanned held row (normalLine ok eq)
          (noSpaces _ eq) (by omega : 130000032+784000 ≤ g)
        obtain ⟨l,rfl⟩ := splitGas k 32
        have saved := request.scan sc.intact
        obtain ⟨p,z,a,le,same,src,active,mode,run⟩ :=
          ready (env:=env) sc.live (sc.frames h.frames) sc.zero saved l
        rw [path,run]
        apply output_match
        rw [← actual]
        exact pass (env:=env) (saved.same same) ⟨data.source,data.bound,data.bytes.same same⟩
          src active mode (by omega)

end GWBasic.Proofs.Text.NumericInput
