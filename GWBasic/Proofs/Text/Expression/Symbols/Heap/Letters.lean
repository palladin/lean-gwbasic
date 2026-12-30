import GWBasic.Proofs.Text.Expression.Symbols.Heap.Compare

/-! Compare the two length-prefixed identifiers, one byte at a time. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (contains occupied entries entry chars view)
open ImageIndex (opcode codeSize)
variable {row : Binding} {older rows : List Binding} {x y : Word} {ptr off : Nat}


verify_text L.compareLetter_12 .. L.compareLetter_24

abbrev changes : List XReg := [.X0,.X14,.X16,.X20,.X21]
abbrev hit : Int64 := textpc%L.compareLetter_28
abbrev miss : Int64 := textpc%L.followingName

theorem letterPair {a b : UInt8} (h : At n textpc%L.compareLetter s m)
    (base : s.get .X5 = .ofNat 64 ptr) (dest : s.get .X14 = .ofNat 64 p)
    (pos : s.get .X16 = .ofNat 64 i) (lhs : ptr+i < 65536) (rhs : p+i < 65536)
    (left : s.read (.ofNat 64 (ptr+i)) = a) (right : s.read (.ofNat 64 (p+i)) = b) (gas : Nat) :
    ∃ t u, Frame s t [.X20,.X21] ∧ At n (if a=b then textpc%L.compareLetter_16 else miss) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨l,hl,kl,el⟩ := lowLoad (base:=.X5) (off:=.X16) (reg:=.X20) h
    (by rw [base,pos,BitVec.ofNat_add]) lhs left (gas+3)
  obtain ⟨r,hr,kr,er⟩ := lowLoad (base:=.X14) (off:=.X16) (reg:=.X21) hl
    (by simp [get_put,dest,pos,BitVec.ofNat_add]) rhs (b:=b) (by exact right) (gas+2)
  obtain ⟨t,z,fz,hz,kz,test,ez⟩ := compareByte hr (a:=a) (b:=b)
    (by simp [get_put]) (by simp [get_put]) (gas+1)
  obtain ⟨u,last',ku,eu⟩ := hz.step (textstep%L.compareLetter_12 _) gas
  refine ⟨t,u,((Frame.refl.put (by decide)).put (by decide)).trans (fz.weaken (by decide)),
    ?_,kl.trans (kr.trans (kz.trans ku)),el.trans (er.trans (ez.trans eu))⟩
  by_cases eq : a=b
  · rw [ite_eq_left eq]
    simp only [test.mpr eq,Bool.not_true,Bool.false_eq_true,↓reduceIte] at last'
    exact last'
  · rw [ite_eq_right eq]
    simp only [Bool.eq_false_iff.mpr (mt test.mp eq),Bool.not_false,↓reduceIte] at last'
    exact last'

theorem increment (h : At n textpc%L.compareLetter_16 s m)
    (pos : s.get .X16 = .ofNat 64 i) (len : s.get .X8 = .ofNat 64 (i+1+j))
    (small : i+1+j ≤ 40) (gas : Nat) :
    ∃ t u, Frame s t [.X16] ∧ At n (if j=0 then hit else textpc%L.compareLetter) t u ∧
      CPU.PreservesUpper m.data u.data ∧ t.get .X16 = .ofNat 64 (i+1) ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,ha,ka,ea⟩ := h.step (textstep%L.compareLetter_16 _) (gas+2)
  obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.compareLetter_20 _) (gas+1)
  obtain ⟨u,hu,ku,eu⟩ := hb.step (textstep%L.compareLetter_24 _) gas
  have cmp : (BitVec.ofNat 64 i + 1 ≥ BitVec.ofNat 64 (i+1+j)) ↔ j=0 := by
    rw [ge_iff_le,BitVec.le_def,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    change _ % _ ≤ (_ + 1) % _ ↔ _
    omega
  let q := s.put .X16 (s.get .X16 + 1)
  refine ⟨compared q .X16 (q.get .X8 <<< (0:Nat)),u,(Frame.refl.put (by decide)).cmp,?_,ka.trans (kb.trans ku),
    by simp [q,get_compared,get_put,pos,BitVec.ofNat_add],ea.trans (eb.trans eu)⟩
  have choice : (compared q .X16 (q.get .X8 <<< (0:Nat))).ge = decide (j=0) := by
    simp [q,compared_ge,get_put,pos,len]
    exact cmp
  change At n (if !(compared q .X16 (q.get .X8 <<< (0:Nat))).ge then textpc%L.compareLetter else hit) _ _ at hu
  rw [choice] at hu
  by_cases eq : j=0
  · rw [ite_eq_left eq]
    simp only [decide_eq_true eq,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hu
    exact hu
  · rw [ite_eq_right eq]
    simp only [decide_eq_false eq,Bool.not_false,↓reduceIte] at hu
    exact hu

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
