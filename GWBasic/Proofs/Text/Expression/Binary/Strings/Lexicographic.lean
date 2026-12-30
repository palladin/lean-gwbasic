import GWBasic.Proofs.Text.Expression.Binary.Strings.Order

/-! Complete the string comparison for every possible pair of suffixes, including empty strings. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Strings

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared byte_widen)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code)
open Spec.Expression (Infix)
open Spec.Session (perform)
open High (Mapped HasByte writeByte)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {p q : Word} {b : UInt8} {x y : String} {op : Infix}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}

variable {cs ds : List Char} {c f : Char} {o : Ordering}


theorem compareBytes (h : At n textpc%L.compareBytes s m) (scan : Scan s m.data p q i cs ds)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t fetched ∧ At n (decision (compare cs ds)) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+11*cs.length+4) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction cs generalizing s m i ds gas with
  | nil =>
    obtain ⟨t,fr,path⟩ := lengthsPath scan
    obtain ⟨g,u,le,last,kept,eq⟩ := h.walk path gas
    have target : check [] ds = decision (compare [] ds) := by cases ds <;> rfl
    rw [target] at last
    exact ⟨g,t,u,le,fr.weaken (by decide),last,kept,eq⟩
  | cons c cs ih =>
    rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc]
    obtain ⟨q,fq,path⟩ := lengthsPath scan
    obtain ⟨j,b,lo,hb,kb,x⟩ := h.walk path (gas+11*cs.length+11)
    cases ds with
    | nil => exact ⟨j,q,b,by omega,fq.weaken (by decide),hb,kb,x⟩
    | cons f ds =>
      obtain ⟨l,rfl⟩ := splitGas j 7
      obtain ⟨k,t,u,le,ft,last,after,ku,y⟩ := onePair hb (scan.keep fq kb) l
      have fr := (fq.weaken (by decide)).trans ft
      have kept := kb.trans ku
      rw [List.compare_cons_cons]
      cases ord : compare c f with
      | lt =>
        rw [ord] at last
        exact ⟨k,t,u,by omega,fr,last,kept,x.trans y⟩
      | gt =>
        rw [ord] at last
        exact ⟨k,t,u,by omega,fr,last,kept,x.trans y⟩
      | eq =>
        rw [ord] at last
        obtain ⟨a,rfl⟩ := splitGas k (11*cs.length+4)
        obtain ⟨g,v,w,low,fv,endAt,kw,z⟩ := ih last after a
        rw [←Nat.add_assoc] at y
        exact ⟨g,v,w,by omega,fr.trans fv,endAt,kept.trans kw,(x.trans y).trans z⟩

end GWBasic.Proofs.Text.Expression.Binary.Strings
