import GWBasic.Proofs.Text.Poke.Data
import GWBasic.Proofs.Text.Evaluation.Check

/-! Coerce the offset before the comma and before any effects of evaluating the byte. -/

namespace GWBasic.Proofs.Text.Poke

open Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}

open Evaluation
open Guest (Lookup)
variable {off : Nat} {tail : Code}


theorem separator (h : Focus w env shadow r loc lines last n xs textpc%L.pokeCommand_12 s m)
    (z : Int16) (addr : s.get .X17 = .ofNat 64 z.toUInt16.toNat)
    (low : budget {} xs ≤ gas+430) :
    Matches (Related P) (comma w loc lines (rest xs) (args xs) env (env.state w pending) z.toInt)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2 (by unfold budget at low;omega)
  obtain ⟨t,u,fr,hf,eq⟩ := h.require 44 textpc%L.pokeCommand_20
    (textstep%L.pokeCommand_12 _) (fun a => textstep%L.pokeCommand_16 a) j
  rw [eq]
  by_cases test : head xs = 44
  · rw [ite_eq_left test] at hf
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ',' :: ts := Control.Path.symbol hf.input.toTail.toTokens test
    obtain ⟨input,ate,first⟩ := hf.input.punct (by decide)
    have price := Calls.price {} hf.input ate
    obtain ⟨i,rfl⟩ := splitGas j (skipCost ts+1)
    obtain ⟨b,hb,kb,eb⟩ := hf.machine.step (textstep%L.pokeCommand_20 _) (i+skipCost ts)
    have next := hf.move (rs:=[.X2]) (Frame.refl.put (by decide)) hb kb
    obtain ⟨q,d,fq,ha,path⟩ := next.advance input ate (dst:=textpc%L.pokeCommand_28)
      (textstep%L.pokeCommand_24 _) i
    rw [←Nat.add_assoc i,eb,path,first,←ate.next,comma,Binary.Logic.integer]
    exact readData ha (by rw [fq.reg _ (by decide),get_put,ite_eq_left rfl,
      fr.reg _ (by decide),addr]) z.toUInt16.toNat_lt (trimmed hf.input.toTail.toTokens.tail).symm (by omega)
  rw [ite_eq_right test] at hf
  have no : ¬∃ ts, args xs = .char ',' :: ts := mt (h.input.toTail.toTokens.begins 44).mpr test
  unfold comma
  split
  · rename_i eq;exact (no ⟨_,eq⟩).elim
  exact hf.active.syntaxError Control.Repair.correction pending (by unfold budget at low;omega)

theorem read (h : Focus w env shadow r loc lines last n xs textpc%L.pokeCommand_4 s m)
    (enough : budget {} xs+67 ≤ gas) :
    Matches (Related P) (run w env pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  rw [source]
  apply Evaluation.atom h pending _ h.input.spaces (dst:=textpc%L.pokeCommand_8)
    (textstep%L.pokeCommand_4 _) enough
  intro e ys t u k v g used top result pay
  change budget {} ys ≤ g + 41 at pay
  rw [←used.next]
  dsimp only [address]
  apply Coercion.wordCall Control.Repair.correction pending _ top result.result
    (next:=textpc%L.pokeCommand_12) (textstep%L.pokeCommand_8 _) (need:=g-381)
    (by unfold budget at pay;omega) (by unfold budget at pay;omega)
  intro z a i j ready val low
  exact separator (focus ready) i val (by omega)

end GWBasic.Proofs.Text.Poke
