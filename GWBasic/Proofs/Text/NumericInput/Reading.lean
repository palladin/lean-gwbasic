import GWBasic.Proofs.Text.NumericInput.Normalized
import GWBasic.Proofs.Text.Expression.Segment
import GWBasic.Proofs.Interactive.Input.Sign
import GWBasic.Proofs.Text.Expression.Number
import GWBasic.Proofs.Text.Expression.Point

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size)
open Spec (Code Token spaces Value)
open Record (unpack)
open Core
open Entry (Frame get_put get_compared compared compared_eq compared_ge located leading)
open Entry.Flow.Input (passId passKeep signed fieldRegs Field Malformed)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path)
open Control.Path (nextRegs)
open Kraken.AArch64 (XReg)

variable {xs ys : Code} {x : Token} {v : Value} {s t u : CPU.State} {b : UInt8} {gas last n k : Nat}
  {pc dst : Int64} {neg : Bool} {rs : List XReg} {field : Field}

/-! X6 distinguishes the two INPUT passes from expression evaluation. A negative sign takes one trip through the shared numeric negation code. -/

verify_text L.atomEnd .. L.atomEnd_8
verify_text L.specialResult .. L.specialResult_8
verify_text L.inputMagnitude .. L.inputMagnitude_12

theorem toMagnitude (pass : passId s) :
    ∃ t, Path 6 textpc%L.atomEnd s textpc%L.inputMagnitude t ∧ Frame s t [.X0] := by
  let a := compared (s.put .X0 64000) .X6 ((s.put .X0 64000).get .X0 <<< 0)
  have first := steps% L.atomEnd .. L.atomEnd_8 from s
  rw [ite_eq_left (by rcases pass with h|h <;> simp [compared_ge,get_put,h])] at first
  have second := steps% L.specialResult .. L.specialResult_8 from a
  rw [ite_eq_left (by rcases pass with h|h <;> simp [a,compared_ge,get_compared,get_put,h])] at second
  have path := first.add second
  refine ⟨_,path,?_⟩
  unfold a
  keep_registers

abbrev negRegs : List XReg := .X5 :: Entry.Scan.Extended.Conversion.negRegs

theorem magnitude (pass : passId s) (held : Holds s v)
    (flag : s.get .X5 = if neg then 1 else 0) :
    ∃ t, Path 375 textpc%L.inputMagnitude s textpc%L.inputValue t ∧
      Frame s t negRegs ∧ Holds t (signed neg v) := by
  let a := compared s .X5 0
  have fa : Frame s a [] := .cmp .refl
  have first := steps% L.inputMagnitude .. L.inputMagnitude_4 from s
  cases neg with
  | false =>
    rw [ite_eq_left (by simp [compared_eq,flag])] at first
    exact ⟨a,first.extend (by decide),fa.weaken (by decide),held.frame fa⟩
  | true =>
    rw [ite_eq_right (by simp [compared_eq,flag])] at first
    let d := a.put .X5 0
    have fd : Frame s d [.X5] := Frame.refl.cmp.put (by decide)
    have begin : Path 4 textpc%L.inputMagnitude s textpc%L.negate d :=
      first.add (steps% L.inputMagnitude_8 .. L.inputMagnitude_12 from a)
    obtain ⟨g,f,_,path,ff,val⟩ := Entry.Scan.Extended.Conversion.negate (held.frame fd) 0
    have call : Path 363 textpc%L.negate d textpc%L.atomEnd f := Path.segment path (by omega)
    obtain ⟨u,back,fu⟩ := toMagnitude (passKeep (passKeep pass fd) ff)
    have zero : u.get .X5 = 0 := by
      rw [fu.reg _ (by decide),ff.reg _ (by decide)]
      simp [d,get_put]
    have finish := steps% L.inputMagnitude .. L.inputMagnitude_4 from u
    rw [ite_eq_left (by simp [compared_eq,zero])] at finish
    have fr : Frame s u negRegs := ((fd.weaken (by decide)).trans
      (ff.weaken (by decide))).trans (fu.weaken (by decide))
    exact ⟨_,((begin.add call).add back).add finish,fr.cmp,
      (val.frame fu).frame (Frame.refl.cmp : Frame u (compared u .X5 0) [])⟩

theorem endAtom (pass : passId s) (held : Holds s v)
    (flag : s.get .X5 = if neg then 1 else 0) :
    ∃ t, Path 381 textpc%L.atomEnd s textpc%L.inputValue t ∧
      Frame s t negRegs ∧ Holds t (signed neg v) := by
  obtain ⟨u,first,fu⟩ := toMagnitude pass
  obtain ⟨t,run,ft,val⟩ := magnitude (passKeep pass fu) (held.frame fu)
    ((fu.reg _ (by decide)).trans flag)
  exact ⟨t,first.add run,(fu.weaken (by decide)).trans ft,val⟩

/-! A valid field leaves X1 at the first unread token. Its remaining byte budget pays for the later fields. An early rejection must rule out every valid continuation of the row. -/

def cost (xs : Code) := 32 * size xs

inductive Reading (limit last : Nat) (pc : Int64) (s : CPU.State) (result : Field) : Prop where
  | bad {t : _} (path : Path limit pc s textpc%L.redoInput t) (fr : Frame s t fieldRegs)
      (fail : Malformed result)
  | done {t v ys k : _} (fuel : k + cost ys ≤ limit) (path : Path k pc s textpc%L.inputValue t)
      (fr : Frame s t fieldRegs) (eq : result = some (v,unpack ys))
      (src : Normalized ys) (cur : Cursor last (packed ys) t) (val : Holds t v)

theorem Reading.before {limit : Nat} (h : Reading k last dst t field)
    (path : Path n pc s dst t) (fr : Frame s t rs) (fuel : n+k ≤ limit)
    (ok : rs ⊆ fieldRegs := by decide) : Reading limit last pc s field := by
  cases h with
  | bad run ft fail => exact .bad ((path.add run).extend fuel) ((fr.weaken ok).trans ft) fail
  | done bound run ft yes src cur val =>
    exact .done (by omega) (path.add run) ((fr.weaken ok).trans ft) yes src cur val

theorem Normalized.leading (h : Normalized xs) : Entry.leading (packed xs) = 0 := by
  have eq := h.tokens.length
  rw [h.skip] at eq
  omega

theorem advanceTokens (tokens : Tokens xs) (clean : spaces xs = xs) (cur : Cursor last (b::packed xs) s)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar
      (s.put .X30 dst.toUInt64.toBitVec))) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t, Path 7 pc s dst t ∧ Frame s t nextRegs ∧ Cursor last (packed xs) t := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  have fa : Frame s a [.X30] := Frame.refl.put (by decide)
  have link : CPU.returnPC a .X30 = dst := by unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl]
  obtain ⟨t,ft,ptr,run⟩ := Control.Path.nextChar (keep cur fa) 0
  have len := tokens.length
  rw [clean] at len
  rw [tokens.bytes,clean] at ptr
  rw [link,show leading (packed xs) = 0 by omega] at run
  have path := (Path.step bl plain).add (Path.ofZero run)
  exact ⟨t,path,(fa.weaken (by decide)).trans (ft.weaken (by decide)),ptr⟩

theorem advance (h : Normalized xs) (cur : Cursor last (b::packed xs) s)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar
      (s.put .X30 dst.toUInt64.toBitVec))) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t, Path 7 pc s dst t ∧ Frame s t nextRegs ∧ Cursor last (packed xs) t :=
  advanceTokens h.tokens h.skip cur bl plain

theorem cost_tail (x : Token) (xs : Code) : 32 + cost xs ≤ cost (x :: xs) := by
  have nonempty : 0 < (tokenBytes x).length := by
    cases x with
    | numeric v => cases v <;> exact Nat.zero_lt_succ _
    | _ => exact Nat.zero_lt_succ _
  unfold cost
  rw [Entry.Flow.size_cons]
  omega

open Expression.Temps (Init)

theorem numeric (h : Normalized (.numeric v :: xs)) (cur : Cursor last (packed (.numeric v::xs)) s)
    (init : Init s) (pass : passId s) (flag : s.get .X5 = if neg then 1 else 0) :
    Reading (450 + cost (.numeric v::xs)) last (Expression.Number.entry v.kind) s
      (some (signed neg v, spaces (unpack xs))) := by
  have tail := h.tail (Expression.Number.aligned h.aligned)
  obtain ⟨g,b,_,run,fr,ptr,val⟩ := Expression.Number.read cur tail.tokens init
    (gas:=71) (need:=0) (by rw [tail.leading];decide)
  have path := Path.segment run (n:=71) (by omega)
  obtain ⟨t,finish,ft,held⟩ := endAtom (passKeep pass fr) val ((fr.reg _ (by decide)).trans flag)
  rw [tail.skip] at ptr
  rw [tail.source]
  exact .done (by have := cost_tail (.numeric v) xs;omega) (path.add finish)
    ((fr.weaken (by decide)).trans (ft.weaken (by decide))) rfl tail (keep ptr ft) held

end GWBasic.Proofs.Text.NumericInput
