import GWBasic.Proofs.Text.Expression.Symbols.Heap.Build

/-! Interpret the zero-filled bytes as an array of defaults for all four BASIC storage types. -/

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


theorem inView (buf : bytesAt s p bs) (lo : 1024 ≤ p) (hi : p+bs.length ≤ 61324) :
    contains (view s) p bs := by
  intro i lt
  rw [view,ite_eq_left (by omega)]
  exact buf _ lt

theorem defaultCell (sym : Symbol) (buf : contains (view s) p (List.replicate sym.size 0)) :
    Variables.cell (view s) p sym sym.zero := by
  cases sym with
  | mk name kind =>
    cases kind with
    | none =>
      refine ⟨rfl,by decide,by simp,?_⟩
      intro i lt
      change i < 1 at lt
      obtain rfl : i=0 := by omega
      have read := buf 0 (by rw [List.length_replicate];change 0<256;decide)
      rw [List.getElem_replicate] at read
      exact read
    | some k =>
      cases k <;> exact ⟨rfl,buf⟩

theorem fields (h : Built s (start (fresh sym ix) rows) sym ix rows)
    (id : Label r last ptr sym) (lim : Indices ix) (fit : occupied (fresh sym ix::rows) ≤ 60300) :
    entry (view s) (fresh sym ix) rows := by
  obtain ⟨lo,hi⟩ := region fit
  have enough : start (fresh sym ix) rows + 56 + payloadSize sym ix ≤ 61324 := by
    have eq : payloadSize sym ix = sym.size * (fresh sym ix).cells.size := by
      simp only [payloadSize,Binding.size, Nat.add_sub_cancel_left];rfl
    rw [eq];exact hi
  refine ⟨id.small.1,id.small.2,id.chars,?_,?_,?_,?_,?_,inView (p:=start (fresh sym ix) rows + 10) (bs:=chars sym.name) h.spelling (by omega) ?_,?_⟩
  · simpa [fresh] using lim.1
  · simp only [fresh,List.mem_map]
    rintro n ⟨x,mem,rfl⟩
    have := lim.2 _ mem
    omega
  · simp [fresh]
  · have eq := inView h.head lo (by rw [prefixLen];omega)
    simpa only [fresh,start,List.length_map,prefixBytes,codeOf] using! eq
  · have eq := inView h.dims (by omega) (by rw [dimsLen];omega)
    rcases shortList lim.1 with rfl|⟨a,rfl⟩|⟨a,b,rfl⟩ <;> exact eq
  · rw [lengths];have := id.small;omega
  · intro j lt
    have f : (fresh sym ix).cells[j] = sym.zero := by simp [fresh]
    rw [f]
    have count : (j+1)*sym.size ≤ payloadSize sym ix := by
      have mul := Nat.mul_le_mul_right sym.size lt
      rw [payloadSize,Binding.size,Nat.add_sub_cancel_left,Nat.mul_comm _ (fresh sym ix).cells.size]
      exact mul
    rw [Nat.succ_mul] at count
    have buf := inView h.zeros (by omega) (by rw [List.length_replicate];omega)
    apply defaultCell sym
    intro i le
    rw [List.length_replicate] at le
    have read := buf (j*sym.size+i) (by rw [List.length_replicate];omega)
    rw [List.getElem_replicate] at read ⊢
    rw [Nat.add_assoc]
    exact read

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
