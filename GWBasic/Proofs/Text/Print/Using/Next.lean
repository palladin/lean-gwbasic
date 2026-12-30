import GWBasic.Proofs.Text.Print.Using.Delimiter

/-! Use the remaining source length as a decreasing bound, including the first mandatory value and the optional final separator. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}
open Expression.Calls (Space Slot)
open Spec.Text (Field)
variable {fmt : Field}

open ImageIndex (opcode codeSize)
variable {pat : Pattern} {off cols col : Nat} {str : String}

open Entry.Flow (head packed size)
open Entry.Store.Extended (CodeOK)
open Entry.Packed (Holds)
open Statement (Fragment Cursor)
open Expression (Stack args rest budget Input Success Top Consumed)
open Expression.Temps (Kept Count skipCost)
open Spec (Code Datum)
open Spec.Session (perform lift)
open Evaluation (Focus)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {stop : Nat} {xs ys raw tail : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}

open Entry.Test (Case Checks)
open Statement (delimiter)
variable {steps : List Nat}


def Values (P : Invariant) (steps : List Nat) : Prop :=
  ∀ {w env shadow r loc lines stop n xs s m gas pat},
    View w env shadow r loc lines stop n xs textpc%L.usingItem s m → Resident pat n m.data →
    (args xs).length < steps.length → (pending : Spec.Pending) → cost xs + 100000 ≤ gas →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (values w env.width pat.fmt steps (args xs)) (Evaluation.resume loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m))

theorem another (ih : Values P steps)
    (h : View w env shadow r loc lines stop n (.char c::xs) textpc%L.usingNext s m)
    (res : Resident pat n m.data) (punct : Screen.punctuation c)
    (fit : (args (.char c::xs)).length ≤ steps.length)
    (enough : cost (.char c::xs) + 60000 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (separated (args xs))
      (next w env.width pat.fmt steps loc (Evaluation.resume loc lines (rest (.char c::xs)))))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨input,used,_⟩ := h.input.punct punct
  have := used.shorter
  have := paid used
  have := Evaluation.skipNext h.input.toTail
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨a,b,kb,ha,eb⟩ := h.advance input used (dst:=textpc%L.usingNext_4) (textstep%L.usingNext _) j
  obtain ⟨t,fr,path⟩ := decideEnd ha.cursor input
  obtain ⟨l,rfl⟩ := splitGas j 5
  obtain ⟨g,u,low,last,k,eq⟩ := ha.machine.walk path l
  have ready := ha.move fr last k
  rw [eb,eq,separated,←Expression.trimmed h.input.toTail.toTokens.tail,←used.next]
  by_cases done : args (Spec.spaces xs) = []
  · rw [ite_eq_left done] at ready
    rw [ite_eq_left (by rw [done];rfl)]
    have := Print.base (xs:=Spec.spaces xs)
    exact trailing ready done (by omega)
  rw [ite_eq_right done] at ready
  rw [ite_eq_right (by simpa using done)]
  exact ih ready (res.keep (kb.trans k)) (by omega) pending (by omega)

theorem continueList (ih : Values P steps)
    (h : View w env shadow r loc lines stop n xs textpc%L.fieldOutput_48 s m)
    (res : Resident pat n m.data) (fit : (args xs).length ≤ steps.length)
    (enough : cost xs + 60004 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (suffix env.width raw (args xs))
      (next w env.width pat.fmt steps loc (Evaluation.resume loc lines (rest xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨t,fr,path⟩ := decideSeparator h.cursor
  obtain ⟨j,rfl⟩ := splitGas gas 4
  obtain ⟨g,u,low,last,k,eq⟩ := h.machine.walk path j
  have ready := h.move fr last k
  rw [eq]
  by_cases sep : head xs = 59 ∨ head xs = 44
  · rw [ite_eq_left sep] at ready
    rcases sep with semi|comma
    · obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ';'::ts := Control.Path.symbol h.input.toTail.toTokens semi
      rw [(h.input.punct (by decide)).2.2]
      exact another ih ready (res.keep k) (by decide) fit (by omega)
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ','::ts := Control.Path.symbol h.input.toTail.toTokens comma
    rw [(h.input.punct (by decide)).2.2]
    exact another ih ready (res.keep k) (by decide) fit (by omega)
  rw [ite_eq_right sep] at ready
  have ok := h.input.toTail.toTokens
  have := Print.base (xs:=xs)
  unfold suffix
  split
  · rename_i ts e
    exact (sep (.inl ((ok.begins 59).mpr ⟨ts,e⟩))).elim
  · rename_i ts e
    exact (sep (.inr ((ok.begins 44).mpr ⟨ts,e⟩))).elim
  exact newline ready (by omega)

end GWBasic.Proofs.Text.Print.Using
