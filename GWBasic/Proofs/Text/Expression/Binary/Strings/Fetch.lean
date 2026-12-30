import GWBasic.Proofs.Text.Expression.Binary.Strings.Ends

/-! Read two characters when neither suffix is empty, keeping the next pair of suffixes ready. -/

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


abbrev fetched : List XReg := [.X8,.X0,.X16]

theorem fetch (h : At n textpc%L.compareBytes_16 s m)
    (scan : Scan s m.data p q i (c::cs) (f::ds)) (gas : Nat) :
    ∃ t u, Frame s t fetched ∧ At n textpc%L.compareBytes_28 t u ∧
      Scan t u.data p q (i+1) cs ds ∧ t.get .X0 = .ofNat 64 c.toNat ∧
      t.get .X16 = .ofNat 64 f.toNat ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,kb,first⟩ := h.step (textstep%L.compareBytes_16 s) (gas+2)
  let a := s.put .X8 (s.get .X8 + 1)
  have idx : a.get .X8 = BitVec.ofNat 64 (i+1) := by simp [a,get_put,scan.index,BitVec.ofNat_add]
  have addr : a.get .X19 + a.get .X8 = cell p (i+1) := by rw [idx];simp [a,get_put,cell,scan.first]
  obtain ⟨v,hv,kv,second⟩ := indexedLoad (r := .X0) hb addr (scan.left.keep kb).head (gas+1)
  let j := a.put .X0 (CPU.widen c.toNat.toUInt8)
  have src : j.get .X20 + j.get .X8 = cell q (i+1) := by
    have pos : a.get .X20 = address q := by simp [a,get_put,scan.second]
    simp [j,get_put,idx,pos,cell]
  obtain ⟨u,last,ku,third⟩ := indexedLoad (r := .X16) hv src (scan.right.keep (kb.trans kv)).head gas
  let t := j.put .X16 (CPU.widen f.toNat.toUInt8)
  have fr : Frame s t fetched := by unfold t j a;keep_registers
  have kept := kb.trans (kv.trans ku)
  refine ⟨t,u,fr,last,⟨scan.left.tail.keep kept,scan.right.tail.keep kept,?_,
    (fr.reg _ (by decide)).trans scan.first,(fr.reg _ (by decide)).trans scan.second,?_,?_⟩,
    ?_,?_,kept,(first.trans second).trans third⟩
  · simp [t,j,get_put,idx]
  · rw [fr.reg _ (by decide),scan.len,List.length_cons,show i+(cs.length+1) = i+1+cs.length by omega]
  · rw [fr.reg _ (by decide),scan.size,List.length_cons,show i+(ds.length+1) = i+1+ds.length by omega]
  · have le := scan.left.bytes c List.mem_cons_self
    simp [t,j,get_put,fromByte (by omega : c.toNat < 256)]
  · have le := scan.right.bytes f List.mem_cons_self
    simp [t,get_put,fromByte (by omega : f.toNat < 256)]

end GWBasic.Proofs.Text.Expression.Binary.Strings
