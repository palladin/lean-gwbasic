import GWBasic.Proofs.Text.Segment.Source
import GWBasic.Proofs.Text.Evaluation.Check
import GWBasic.Proofs.Text.Control.Marker
import GWBasic.Proofs.Text.Screen.KeySpec
import GWBasic.Proofs.Text.Statement.Handler

namespace GWBasic.Proofs.Text.Segment

open Evaluation
open Expression
open Core AArch64 Interactive
open Control (Active Tail Tokens SourceAt)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces space_free)
open Statement (Fragment normalized handler body Command Cursor)
open Spec (Code spaces Datum)
open Record (unpack)
open Temps (Count skipCost)
open Spec.Session (perform)
open Screen (mark)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat} {a n need : Nat} {v : Datum}
  {pending : Spec.Pending} {k : Success} {b : UInt8} {raw : Code} {rs : List XReg}
  {seg : Option Nat} {e : MachineData}

/-! Commit the segment before testing for a trailing syntax error. -/

verify_text L.defCommand .. L.defCommand_20
verify_text L.defCommand_28 .. L.readSegment_12
verify_text L.readSegment_20 .. L.readSegment_20

theorem finish (h : Focus w env shadow r loc lines last n xs (site seg) s m)
    (arg : seg.isSome → s.get .X17 = value seg) (bound : seg.getD 4096 < 65536)
    (enough : 2000008 ≤ gas) :
    Matches (Related P) (Evaluation.finish loc lines (rest xs) (set seg env) (env.state w pending) (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨t,h',eq⟩ := update h.active arg bound (j+1)
  have jump : Block.atInstruction (next seg) s = .ok (.internal,located textpc%L.afterStatement s) := by
    cases seg
    · exact textstep%L.defCommand_28 s
    · exact textstep%L.readSegment_20 s
  obtain ⟨b,ha,_,eq'⟩ := h'.advance (rs:=[]) .refl jump j (by cases seg <;> simp only [next,Option.isSome] <;> decide +kernel)
  rw [eq,eq']
  exact finishStatement h.ok h.input.toTail h.input.aligned h.source ha h.cursor pending (by omega)

theorem read (h : Focus w env shadow r loc lines last n xs textpc%L.readSegment_4 s m)
    (trim : spaces raw = args xs) (enough : budget {} xs+67 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.read w raw) (assign loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  apply Evaluation.atom h pending _ trim (dst:=textpc%L.readSegment_8) (textstep%L.readSegment_4 _) enough
  intro e ys t u k v g used top result pay
  rw [←used.next]
  dsimp only [assign]
  apply Coercion.wordCall Control.Repair.correction pending _ top result.result
    (next:=textpc%L.readSegment_12) (textstep%L.readSegment_8 _) (need:=2000009)
    (by unfold budget at pay;omega) (by decide)
  intro a b z i ready val low
  obtain ⟨j,rfl⟩ := splitGas i 1
  obtain ⟨b',at',kept,eq⟩ := ready.machine.step (textstep%L.readSegment_12 _) j
  have f := (focus ready).move (rs:=[.X17]) (Frame.refl.put (by decide)) at' kept
  rw [eq]
  simp only [Binary.Logic.integer]
  apply finish (seg:=some z.toUInt16.toNat) f _ z.toUInt16.toNat_lt (by omega)
  intro _
  simp [get_put,val,value,BitVec.ofNat_add]

/-! Check the SEG marker and distinguish an omitted segment from an explicit expression. -/

theorem arguments (h : Focus w env shadow r loc lines last n xs textpc%L.defCommand_16 s m)
    (enough : 131510000 ≤ gas) :
    Matches (Related P) (argument w env pending loc lines (rest xs) (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,_,hf,eq⟩ := h.test 61 textpc%L.readSegment textpc%L.defCommand_24
    (textstep%L.defCommand_16 _) (fun a => textstep%L.defCommand_20 a) j
  rw [eq]
  by_cases test : head xs = 61
  · rw [ite_eq_left test] at hf
    obtain ⟨ts,rfl⟩ := Control.Path.symbol hf.input.toTail.toTokens test
    obtain ⟨input,used,first⟩ := hf.input.punct (by decide)
    have cost := skipNext hf.input.toTail
    obtain ⟨i,rfl⟩ := splitGas j (skipCost ts)
    obtain ⟨b,d,_,ha,path⟩ := hf.advance input used (dst:=textpc%L.readSegment_4)
      (textstep%L.readSegment _) i
    rw [path,first,←used.next]
    exact read ha (trimmed hf.input.toTail.toTokens.tail).symm (Nat.le_trans (Evaluation.bound input) (by omega))
  · rw [ite_eq_right test] at hf
    unfold argument
    split
    · rename_i eq
      exact False.elim (test ((h.input.toTail.toTokens.begins 61).mpr ⟨_,eq⟩))
    · exact finish (seg:=none) hf (by simp) (by decide) (by omega)

theorem marker (a : Tokens xs) (h : head xs = 158) : ∃ ys, xs = mark 158 :: ys := by
  cases xs with
  | nil => contradiction
  | cons t xs =>
    refine ⟨xs,?_⟩
    rw [head,packed,Statement.first_token] at h
    cases t with
    | keyword k => cases k <;> contradiction
    | char d =>
      have code := Statement.char_code a.ok
      change d.toNat.toUInt8 = 158 at h
      rw [h] at code
      rw [←code];rfl
    | numeric v =>
      cases v <;> simp [Interactive.Entry.Store.Extended.tag,tokenBytes,Spec.Value.kind] at h
    | _ => contradiction

theorem afterSeg (h : Input r (mark 158 :: xs)) :
    Input r (spaces xs) ∧ Consumed (mark 158 :: xs) (spaces xs) := by
  obtain ⟨k,target,cs,ok,start⟩ := h.aligned
  have aligned := Screen.following (target := target) (k := k) ok [] start.symm
    (by decide : 126 < (Char.ofNat 158).toNat)
  have shape : Shape .code (Statement.spelling "SEG" ++ unpack xs) := h.shape
  have tail : Tail r xs := h.toTail.drop shape.step.step.step
  have eq : args (mark 158 :: xs) = Statement.spelling "SEG" ++ args xs := rfl
  refine ⟨⟨tail.spaced,aligned.spaces,space_free _⟩,consumedChar h.toTail.toTokens ?_ rfl⟩
  change (args xs).length < (args (mark 158::xs)).length
  rw [eq,List.length_append,show (Statement.spelling "SEG").length = 3 from rfl];omega

theorem start (h : Focus w env shadow r loc lines last n xs textpc%L.defCommand_4 s m)
    (enough : 131520000 ≤ gas) :
    Matches (Related P) (run w env pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,_,hf,eq⟩ := h.require 158 textpc%L.defCommand_12
    (textstep%L.defCommand_4 _) (fun a => textstep%L.defCommand_8 a) j
  rw [eq]
  by_cases test : head xs = 158
  · rw [ite_eq_left test] at hf
    obtain ⟨ts,rfl⟩ := marker hf.input.toTail.toTokens test
    obtain ⟨input,used⟩ := afterSeg hf.input
    have cost := skipNext hf.input.toTail
    obtain ⟨i,rfl⟩ := splitGas j (skipCost ts)
    obtain ⟨b,d,_,ha,path⟩ := hf.advance input used (dst:=textpc%L.defCommand_16)
      (textstep%L.defCommand_12 _) i
    rw [path,accept hf.input]
    exact arguments ha (by omega)
  · rw [ite_eq_right test] at hf
    rw [reject hf.input test]
    exact hf.active.syntaxError Control.Repair.correction pending (by omega)

/-! The DEF SEG command in direct and stored programs. -/

theorem spec (cmd : Command w env) (start : normalized cmd.row = mark 157 :: xs)
    (a : Tokens xs) : cmd.spec = run w env cmd.pending cmd.loc cmd.following
      (spaces xs) := by
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body =
    Statement.spelling "DEF" ++ unpack xs at parsed
  have name := Statement.spelled (ds := "DEF".toList) (by decide)
    (Statement.identifier_edge start (by decide)).split
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  have split : Spec.Parser.splitStatement (Statement.spelling "DEF" ++ unpack xs) =
      (Statement.spelling "DEF" ++ (splitArgs (unpack xs)).1,(splitArgs (unpack xs)).2) := rfl
  rw [split,run,args,rest,←a.source,split_spaces]
  dsimp only
  change Spec.identifier (Statement.spelling "DEF" ++ (splitArgs (unpack xs)).1) =
    ("DEF",(splitArgs (unpack xs)).1) at name
  simp only [name]
  rfl

theorem correct (cmd : Command w env)
    (start : handler (body cmd.row) = .segment)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following textpc%L.defCommand s m)
    (cur : Cursor last (body cmd.row) s) (scratch : Count m.data 0) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,first,tokens,aligned⟩ := Control.markerStart cmd.ok start 157
  rw [spec cmd first tokens]
  rw [Statement.physical cmd.ok,first] at cur
  have full := Tail.start cmd.ok
  rw [first] at full
  have shape : Shape .code (Statement.spelling "DEF" ++ unpack xs) := full.shape
  have tail : Tail cmd.row xs := full.drop shape.step.step.step
  have input : Input cmd.row (spaces xs) := ⟨tail.spaced,aligned.spaces,space_free _⟩
  have cost := skipBound tail
  unfold Statement.reserve at enough
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨t,u,h,eq⟩ := Focus.beginArgs cmd.ok input tokens src a (b:=157) cur scratch
    (dst:=textpc%L.defCommand_4) (textstep%L.defCommand _) j
  rw [eq]
  exact Segment.start h (by omega)

theorem direct (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .segment) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq correct

theorem stored (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .segment) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq correct

end GWBasic.Proofs.Text.Segment
