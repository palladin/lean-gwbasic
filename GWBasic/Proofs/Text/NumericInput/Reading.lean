import GWBasic.Proofs.Text.NumericInput.Magnitude
import GWBasic.Proofs.Text.Expression.Number
import GWBasic.Proofs.Text.Expression.Point

/-! A valid field leaves X1 at the first unread token. Its remaining byte budget pays for the later fields. An early rejection must rule out every valid continuation of the row. -/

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
