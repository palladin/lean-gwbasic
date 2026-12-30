import GWBasic.Proofs.Text.Expression.Builtin.Mid.Copy

/-! A bounded MID$ copy reads exactly the selected characters. A starting index past the end returns the empty string. -/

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

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)
variable {c : Context st dst f} {target : Int64}
variable {done : Action.Done Datum} {x : String} {i : Word}


namespace Mid

open Temps (ptr position plus)
open High (HasByte writeByte)
open Literal (Copied)
variable {j count first : Nat} {e : MachineData} {c : Context st dst .mid}

verify_text L.substringEnd_4 .. L.substringEnd_4

theorem loop (h : At (n+1) textpc%L.substringByte s m)
    (span : Span n i x first count j s m.data) (rem : Nat)
    (left : j + rem = (chars x first count).length) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t regs ∧ At (n+1) textpc%L.substringEnd t u ∧
      Span n i x first count (chars x first count).length t u.data ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+9*rem+4) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction rem generalizing s m j gas with
  | zero =>
    simp only [Nat.add_zero] at left
    subst j
    obtain ⟨g,t,u,le,fr,last',value,k,eq⟩ := guard h span gas
    rw [dest,ite_eq_right (by omega)] at last'
    exact ⟨g,t,u,le,fr.weaken (by decide),last',value,k,eq⟩
  | succ rem ih =>
    have lt : j < (chars x first count).length := by omega
    obtain ⟨g,q,b,le,fq,hq,test,kq,xq⟩ := guard h span (gas+9*rem+9)
    rw [dest,ite_eq_left lt] at hq
    obtain ⟨a,rfl⟩ := splitGas g 5
    obtain ⟨d,e,fd,hd,new,kd,xd⟩ := copy hq test lt a
    obtain ⟨p,rfl⟩ := splitGas a (9*rem+4)
    obtain ⟨l,t,u,le',ft,last',value,kt,xt⟩ := ih hd new (by omega) p
    rw [show gas+9*(rem+1)+4 = gas+9*rem+9+4 by omega]
    rw [←Nat.add_assoc p (9*rem) 4] at xd
    exact ⟨l,t,u,by omega,((fq.weaken (by decide)).trans fd).trans ft,last',value,(kq.trans kd).trans kt,
      xq.trans (xd.trans xt)⟩

theorem result (h : At (n+1) textpc%L.substringEnd s m)
    (span : Span n i x first count (chars x first count).length s m.data) (gas : Nat) :
    ∃ u, At (n+1) textpc%L.functionDone s u ∧ Kept n m.data u.data ∧
      ValueAt n (n+1) s u.data (.str (((x.drop (first-1)).take count).copy)) ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have small := span.small
  have len : (chars x first count).length < 256 := by have := span.amount;rw [length];omega
  have size : CPU.byte (s.get .X3) = (chars x first count).length.toUInt8 := by
    rw [span.index,←widen _ len]
    exact (by decide +kernel : ∀ b : UInt8, CPU.byte (CPU.widen b) = b) _
  obtain ⟨a,ha,stored,ka,mem,xa⟩ := h.field (j := 0) small (by decide) span.slot.base .X3 size (gas+1)
  have pre := span.copied
  rw [List.take_length] at pre
  have copied := pre.finish small len mem
  have str : StringAt a.data (.ofNat 64 n) (String.ofList (chars x first count)) := by
    refine ⟨by rw [BitVec.toNat_ofNat];omega,by simpa using len,?_,?_,?_⟩
    · intro ch inList
      rw [String.toList_ofList] at inList
      exact span.src.bytes ch (List.mem_of_mem_drop (List.mem_of_mem_take inList))
    · simpa [HasByte,ptr,address] using stored
    · intro j bound
      simp only [Variables.chars,String.toList_ofList,List.length_map] at bound
      simp only [Variables.chars,String.toList_ofList,List.getElem_map]
      exact copied j bound
  obtain ⟨u,last',ku,eq⟩ := ha.step (textstep%L.substringEnd_4 s) gas
  rw [slice]
  refine ⟨u,last',ka.trans (.upper ku),⟨Returned.str span.slot.tag ?_,fun _ _ => ?_⟩,xa.trans eq⟩
  · rw [span.slot.idx];exact str.keep ku
  · rw [span.slot.idx,BitVec.toNat_ofNat];omega

end Mid

end Builtin

end GWBasic.Proofs.Text.Expression
