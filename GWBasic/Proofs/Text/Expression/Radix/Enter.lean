import GWBasic.Proofs.Text.Expression.Radix.Loop

/-! Enter the loop from either a hexadecimal/octal tag or a raw digit. -/

namespace GWBasic.Proofs.Text.Expression.Radix

open Interactive
open Interactive.Entry.Store (Text Printable)
open Interactive.Entry.Flow (splitArgs packed head size)
open Interactive.Entry.Flow.Expression.Radix (Base decode range small)
open Statement (Fragment Cursor)
open Spec (Code Token spaces)
open Record (unpack)
open Screen (Aligned)
open Control (Tail Tokens)

variable {r : Fragment} {xs ys : Code} {cs : List Char} {c : Char} {base : Base} {n : Nat}

open Core AArch64
open Interactive.Entry (Frame located get_put splitGas afterSpaces leading inspect read_put)
open Interactive.Entry.Packed (Holds)
open Interactive.Entry.Flow.Expression.Radix (Acc Decoded)
open Interactive.Entry.Scan.Extended (exec more region)
open Interactive.Entry.Scan.Extended.Flow.Expression.Radix (choose accumulate word positive)
open Kraken.AArch64 (MachineState XReg)
open Statement (Changes)
open Control.Path (nextRegs)
open Control.Reference (keep)

open Interactive.Entry.Scan.Extended.Flow.Expression.Radix.Base (test acc finishPC morePC)

variable {s t : CPU.State} {b : UInt8} {gas last need : Nat} {pc dst : Int64}

open Interactive.Entry (compared_eq get_compared)
open Interactive.Entry.Flow.Expression.Radix (decimalDigit)
open Interactive.Entry.Packed (widen_nat)
open Temps (Init)

variable {x : Token}

private theorem selectBase (cur : Cursor last (packed (x::xs)) s)
    (tag : prefixed base x) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4) textpc%L.based s = exec g textpc%L.skipBase t ∧
      Frame s t [.X8] ∧ base.ready t := by
  rw [more (textstep%L.based _),more (textstep%L.based_4 _),more (textstep%L.based_8 _)]
  rcases tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [ite_eq_right (by simp [compared_eq, get_put, cur.head];rfl), more (textstep%L.based_12 _)]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · intro _; simp [get_put]; rfl
  · rw [ite_eq_left (by simp [compared_eq, get_put, cur.head]; change ¬CPU.widen 11 = 12#64; decide)]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · intro _; simp [get_compared, get_put]; rfl

theorem Span.taggedRun (span : Span base cs xs) (tag : prefixed base x)
    (valid : Tokens (seq cs xs)) (cur : Cursor last (packed (x::seq cs xs)) s) (init : Init s)
    (lo : need+41+36*cs.length+leading (packed xs)*5 ≤ gas) :
    Outcome last need base (value base 0 cs) xs s (exec gas textpc%L.based s) := by
  obtain ⟨j,rfl⟩ := splitGas gas 4
  obtain ⟨g,t,le,path,fr,kind⟩ := selectBase cur tag j
  have a : Acc base 0 t := ⟨kind,(fr.reg _ (by decide)).trans init.width,
    (fr.reg _ (by decide)).trans init.sign,(fr.reg _ (by decide)).trans init.mantissa⟩
  have pay : need + price cs xs + 12 + leading (packed (seq cs xs))*5 ≤ g := by
    cases cs with
    | nil => simp only [price,seq,List.map_nil,List.nil_append,List.isEmpty_nil,↓reduceIte];omega
    | cons c cs =>
      rw [span.cost]
      simp only [price,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte];omega
  obtain ⟨k,rfl⟩ : ∃ k, g = k+12+leading (packed (seq cs xs))*5 :=
    ⟨g-(12+leading (packed (seq cs xs))*5),by omega⟩
  have before : Cursor last (head (x::seq cs xs)::packed (seq cs xs)) t := by
    rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact keep cur fr
  obtain ⟨l,u,ge,run,fu,here⟩ := initialFetch.run before valid k
  have pc : resumePC base (seq cs xs) =
      (if head (seq cs xs) = 32 then textpc%L.basedEnd else textpc%L.firstBasedDigit) := by
    rcases tag with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [resumePC,test]
  rw [←pc] at run
  rw [path,run]
  have fit : 0 < base.limit := by cases base <;>decide
  exact Outcome.pre ((fr.weaken (by decide)).trans (fu.weaken (by decide)))
    (loop span valid (a.keep fu) fit here (by omega))

theorem Span.plainRun (span : Span .decimal (c::cs) xs) (valid : Tokens (seq (c::cs) xs))
    (cur : Cursor last (packed (seq (c::cs) xs)) s) (init : Init s)
    (lo : need+45+36*cs.length+leading (packed xs)*5 ≤ gas) :
    Outcome last need .decimal (value .decimal 0 (c::cs)) xs s (exec gas textpc%L.integerDigit s) := by
  obtain ⟨d,test,digit,small⟩ := span.first
  have a : Acc .decimal 0 s := ⟨fun ne => False.elim (ne rfl),init.width,init.sign,init.mantissa⟩
  have decoded : Decoded .decimal s d := by
    rw [decimalDigit] at digit
    split at digit
    · rename_i h
      cases digit
      rw [Decoded,ite_eq_left rfl,cur.head,widen_nat]
      change BitVec.ofNat 64 (head (seq (c::cs) xs)).toNat = _
      rw [Nat.add_sub_of_le h.1]
    · contradiction
  exact one span valid cur a (by decide) test small decoded (loop span.tail valid.tail) (by omega)

end GWBasic.Proofs.Text.Expression.Radix
