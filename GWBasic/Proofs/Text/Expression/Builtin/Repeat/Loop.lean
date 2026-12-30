import GWBasic.Proofs.Text.Expression.Builtin.Repeat.Fill

/-! All iterations of the descending byte copy, including the zero-count exit. -/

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


namespace Repeat

open Temps (ptr start position plus)
open High (HasByte writeByte)
variable {j count : Nat} {ch : Char} {e : MachineData}

verify_text L.repeatByte_8 .. L.repeatByte_12

theorem store (h : At (n+1) textpc%L.repeatByte_4 s m)
    (pos : s.get .X16 = ptr n) (byte : CPU.byte (s.get .X19) = ch.toNat.toUInt8)
    (fill : Fill m.data n count (j+1) ch) (idx : s.get .X20 = .ofNat 64 (j+1)) (gas : Nat) :
    ∃ u, At (n+1) textpc%L.repeatByte_8 s u ∧ Fill u.data n count j ch ∧
      Kept n m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let addr := ptr n + BitVec.ofNat 64 (j+1)
  have := fill.small
  have := fill.short
  have := fill.remaining
  have p : addr.toNat = Temps.start n + (j+1) := plus fill.small (by omega)
  have hi : addr.toNat < 139264 := by rw [p,Temps.start];omega
  have mapped := h.area.mapped addr (by rw [p,Temps.start];omega) hi
  have loc : s.get .X16 + s.get .X20 = addr := by rw [pos,idx]
  have act := Temps.storeIndexed (pc := textpc%L.repeatByte_4) (h.rep.state.data.pc s.pc)
    .X19 .X16 .X20 loc byte mapped
  obtain ⟨after,k,eq⟩ := h.save (by omega : Temps.start n ≤ addr.toNat) hi act gas
  exact ⟨_,after,fill.put,k,eq⟩

theorem loop (h : At (n+1) textpc%L.repeatByte s m)
    (pos : s.get .X16 = ptr n) (byte : CPU.byte (s.get .X19) = ch.toNat.toUInt8)
    (fill : Fill m.data n count j ch) (idx : s.get .X20 = .ofNat 64 j) (gas : Nat) :
    ∃ t u, Frame s t [.X20] ∧ At (n+1) textpc%L.functionDone t u ∧
      Fill u.data n count 0 ch ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+4*j+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  induction j generalizing s m with
  | zero =>
    obtain ⟨u,last',k,eq⟩ := h.branch false .X20 "functionDone" textpc%L.functionDone gas
    rw [idx,ite_eq_left (by decide)] at last'
    exact ⟨s,u,.refl,last',fill.keep k,.upper k,eq⟩
  | succ j ih =>
    have := fill.remaining
    have := fill.short
    have nz : ¬Control.ZeroBranch.take false (s.get .X20) = true := by
      rw [idx,Control.ZeroBranch.take,ite_eq_right (by decide),beq_iff_eq]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat] at this;change _ = 0 at this;omega
    let g := gas+4*j+1
    obtain ⟨a,h₁,k₁,x₁⟩ := h.branch false .X20 "functionDone" textpc%L.functionDone (g+3)
    rw [ite_eq_right nz] at h₁
    obtain ⟨b,h₂,tail,k₂,x₂⟩ := store h₁ pos byte (fill.keep k₁) idx (g+2)
    let q := s.put .X20 (s.get .X20 - 1)
    have fr : Frame s q [.X20] := Frame.refl.put (by decide)
    have next : q.get .X20 = .ofNat 64 j := by
      unfold q
      rw [get_put,ite_eq_left rfl,idx,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨d,h₃,k₃,x₃⟩ := h₂.step (textstep%L.repeatByte_8 s) (g+1)
    obtain ⟨e,h₄,k₄,x₄⟩ := h₃.step (textstep%L.repeatByte_12 q) g
    obtain ⟨t,u,fr',last',value,k₅,x₅⟩ := ih h₄ ((fr.reg _ (by decide)).trans pos)
      (by rw [fr.reg _ (by decide),byte]) (tail.keep (k₃.trans k₄)) next
    rw [show gas + 4*(j+1)+1 = g+4 by unfold g;omega]
    exact ⟨t,u,fr.trans fr',last',value,
      (((Kept.upper k₁).trans k₂).trans (.upper (k₃.trans k₄))).trans k₅,
      x₁.trans (x₂.trans (x₃.trans (x₄.trans x₅)))⟩

end Repeat

end Builtin

end GWBasic.Proofs.Text.Expression
