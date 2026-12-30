import GWBasic.Proofs.Text.Expression.PointSource
import GWBasic.Proofs.Text.Expression.Route

/-! The standalone point evaluates to single-precision zero. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {st : Stack} {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}

namespace Number

open Interactive.Entry.Store (Text)
open Spec (NumericType Value)
open Interactive.Entry (leading afterSpaces)
open Control.Reference (keep)
open Temps (At Count Kept Init)

variable {v : Value}

open Temps (skipCost)
open Spec.Session (perform)

verify_text L.barePoint .. L.barePoint_8

theorem point {fuel : Nat} (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n (.char '.' :: xs) textpc%L.barePoint s m)
    (init : Init s) (enough : budget st (.char '.' :: xs) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st (.char '.' :: xs) pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.primary w (fuel+1) (args (.char '.' :: xs))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨input,used⟩ := pointInput h.input
  have tokens := h.input.toTail.toTokens.tail
  have lt := used.shorter
  have pay : budget st (spaces xs) + 1 + skipCost xs + 1 ≤ gas := by
    have := tokens.length
    unfold budget at enough ⊢
    rw [Interactive.Entry.Flow.size_cons] at enough
    unfold skipCost;omega
  obtain ⟨g,rfl⟩ : ∃ g, gas = g+1+skipCost xs+1 := ⟨gas-(skipCost xs+2),by omega⟩
  let a := s.put .X15 4
  have fr : Frame s a [.X15] := Frame.refl.put (by decide)
  have zero : Holds a (.single ⟨0⟩) := by
    refine ⟨(fr.reg _ (by decide)).trans init.sign, ?_, (fr.reg _ (by decide)).trans init.exponent, ?_⟩
    · simp [a, get_put]; rfl
    · rw [fr.reg _ (by decide), init.mantissa]; rfl
  obtain ⟨b,atA,ua,r1⟩ := h.machine.step (textstep%L.barePoint s) (g+1+skipCost xs)
  have top := h.move fr atA ua
  obtain ⟨t,u,ft,atT,here,ut,r2⟩ := atA.next (b := 46) (dst := textpc%L.barePoint_8) tokens
    top.cursor (textstep%L.barePoint_4 a) (g+1)
  have next := top.advance ft atT (.upper ut) input here (by have := h.capacity;omega)
  obtain ⟨v,endAt,uv,r3⟩ := atT.step (textstep%L.barePoint_8 t) g
  have result := next.move (Frame.refl (rs := [])) endAt uv
  have ret : ValueAt st.floor n t v.data (.num (.single ⟨0⟩)) := ⟨.num (zero.frame ft),fun _ => nofun⟩
  have done := cont used result ret (by omega : budget st (spaces xs) ≤ g)
  rw [trimmed tokens] at done
  rw [r1,r2,r3,show args (.char '.' :: xs) = .char '.' :: args xs by rfl,Spec.Expression.primary]
  · exact done
  all_goals simp

end Number


end GWBasic.Proofs.Text.Expression
