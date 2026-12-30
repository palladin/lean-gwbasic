import GWBasic.Proofs.Text.Expression.ConversionTag

/-! Advance past CINT, CSNG or CDBL. Only a left parenthesis
permits the destination byte to be put on the operator stack. -/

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

namespace Convert
open Spec (NumericType Value Keyword)
open Interactive.Entry.Packed (width)
variable {kind : NumericType} {zs : Code}

open Interactive.Entry (compared compared_eq)

verify_text L.conversionCall .. L.conversionCall_12

theorem entry (h : Top w env shadow r loc lines last dst st n (.keyword (name kind)::xs)
      textpc%L.conversionCall s m)
    (init : Init s) (tag : s.get .X8 = width kind) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last dst st n (spaces xs)
        (if head (spaces xs) = 40 then textpc%L.conversionCall_12 else textpc%L.syntax) t u ∧
      Init t ∧ t.get .X8 = CPU.widen (Group.code (some kind)) ∧
      Console.cycle .terminal (gas+2+Temps.skipCost xs) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  obtain ⟨input,used,_⟩ := source h.input
  have tokens := h.input.toTail.toTokens.tail
  have cur : Cursor last (head (.keyword (name kind)::xs)::packed xs) s := h.cursor
  obtain ⟨q,a,fq,atQ,look,k,x⟩ := h.machine.next (dst := textpc%L.conversionCall_4)
    tokens cur (textstep%L.conversionCall _) (gas+2)
  let t := compared q .X1 40
  have eq : (!t.equal) = true ↔ head (spaces xs) ≠ 40 := by
    simp only [t,compared_eq,look.head,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (Interactive.Entry.Scan.byte_eq (v := 40))
  have path := (Control.Path.more (gas := 1) (textstep%L.conversionCall_4 q)).trans
    (Control.Path.more (gas := 0) (textstep%L.conversionCall_8 t))
  simp only [eq,ite_not] at path
  obtain ⟨u,last,k',y⟩ := atQ.path path gas
  have ft : Frame s t Control.Path.nextRegs := fq.cmp
  have := used.shorter
  have top := h.advance ft last (.upper (k.trans k')) input (keep look (Frame.refl (rs := [])).cmp)
    (by have := h.capacity;omega)
  exact ⟨t,u,top,⟨(ft.reg _ (by decide)).trans init.sign,(ft.reg _ (by decide)).trans init.mantissa,
    (ft.reg _ (by decide)).trans init.width,(ft.reg _ (by decide)).trans init.exponent⟩,
    ((ft.reg _ (by decide)).trans tag).trans (by cases kind <;> rfl),x.trans y⟩

theorem push (h : Top w env shadow r loc lines last dst st n (.char '('::ys)
      textpc%L.conversionCall_12 s m)
    (tag : s.get .X8 = CPU.widen b) (gas : Nat) :
    ∃ t u, Frame s t [.X1] ∧ At n textpc%L.pushOperator t u ∧ CPU.PreservesUpper m.data u.data ∧
      t.get .X1 = CPU.widen b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨u,after,kept,x⟩ := h.machine.step (textstep%L.conversionCall_12 s) gas
  exact ⟨_,u,Frame.refl.put (by decide),after,kept,by rw [get_put,ite_eq_left rfl,tag],x⟩

end Convert

end GWBasic.Proofs.Text.Expression
