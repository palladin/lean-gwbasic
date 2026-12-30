import GWBasic.Proofs.Text.Expression.Symbols.Heap.Isolation

/-! Updating the list head changes exactly one upper word. The saved stack and all string slots remain live. -/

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

variable {ctx : Context st dst ret}

variable {dims : List Nat} {ans : Option Nat}

open Spec.Action (resolve allocate)
variable {done : Action.Done (Binding × Nat)}

open Interactive.Entry (Writes get_write byte_widen)


structure Published (d e : MachineData) (p : Nat) : Prop where
  stack : e.regs.SP = d.regs.SP
  head : HasWord e 65952 p
  memory : ∀ (x : Word) (k : Nat), 65536 ≤ x.toNat → x.toNat+k ≤ 262144 →
    (x.toNat+k ≤ 65952 ∨ 65960 ≤ x.toNat) →
    Mem.loadBytes e.dmem x k = Mem.loadBytes d.dmem x k

theorem Published.upper {f} (h : Published d e p) (k : CPU.PreservesUpper e f) :
    Published d f p := ⟨k.stack.trans h.stack,(k.memory _ _ (by decide) (by decide)).trans h.head,
      fun x n lo hi away => (k.memory _ _ lo hi).trans (h.memory x n lo hi away)⟩

theorem Published.stable (h : Published d e p) : Stable d e :=
  fun x n r => h.memory x n r.1 r.2.1 r.2.2.2.1

theorem Published.string {str : String} (h : Published d e p) (slot : StringAt d x str) :
    StringAt e x str := by
  have pos := address_eq slot.slot
  have le := slot.slot
  refine ⟨le,slot.short,slot.bytes,?_,?_⟩
  · rw [h.memory _ _ (by omega) (by omega) (by omega)]
    exact slot.length
  · intro j bound
    have size : j < str.length := by simpa [Variables.chars,String.length_toList] using bound
    have limit := slot.short
    have addr : (address x + BitVec.ofNat 64 (j+1)).toNat = (address x).toNat + (j+1) := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega
    rw [h.memory _ _ (by omega) (by omega) (by omega)]
    exact slot.chars j bound

theorem Published.native {sp slots} (h : Published d e p) (old : Stack.Native sp slots d) :
    Stack.Native sp slots e := by
  refine ⟨old.lower,old.upper,old.aligned,?_⟩
  intro i v mem
  obtain ⟨lo,hi,read⟩ := old.saved i v mem
  have := old.lower
  refine ⟨lo,hi,?_⟩
  rw [h.memory] <;> first | exact read | rw [BitVec.toNat_ofNat];omega

set_option maxHeartbeats 1500000 in
theorem storeHead (base : d.regs.X26 = 65536) (slot : Zero.Mapped d 65952)
    (value : CPU.val d .X19 = .ofNat 64 p) :
    Machine.cpu ImageIndex.code.labels ⟨d,commitPC⟩ (opcode commitPC) =
      .ok ⟨High.write d 65952 (.ofNat 64 p),textpc%L.haveTop_20⟩ := by
  change Kraken.Effects.run 0 (d.store (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 416))
    (w:=.W64) ((CPU.val d .X19).take 64) (fun u => .done ⟨u,textpc%L.haveTop_20⟩)) = _
  rw [base,value]
  simp only [BitVec.take,BitVec.extractLsb'_eq_self]
  exact High.store slot (value:=.ofNat 64 p) (fun u => .done ⟨u,textpc%L.haveTop_20⟩)

theorem publish (h : At n commitPC s m) (slot : Zero.Mapped m.data 65952)
    (value : s.get .X19 = .ofNat 64 p) (gas : Nat) :
    ∃ u, At n textpc%L.haveTop_20 s u ∧ Published m.data u.data p ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let d := High.write m.data 65952 (.ofNat 64 p)
  have update : Published m.data d p := by
    refine ⟨rfl,High.read ..,?_⟩
    intro x j lo hi apart
    exact High.other _ _ _ (by decide) (by omega) (Or.symm apart)
  have area : Temps.Area d n := ⟨h.area.base,
    (update.memory _ _ (by decide) (by decide) (by decide)).trans h.area.count,
    fun x lo hi => High.single (h.area.mapped x lo hi) _ _⟩
  have rep : CPU.DataRep s d := High.data (h.rep.state.data.pc s.pc) _ (by decide) (by decide)
  have step := storeHead h.area.base slot ((h.rep.state.data.vars .X19).trans value)
  exact ⟨_,⟨Zero.represents (dst:=textpc%L.haveTop_20) h.rep rep rfl,area⟩,update,
    Zero.internal gas h.rep step⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
