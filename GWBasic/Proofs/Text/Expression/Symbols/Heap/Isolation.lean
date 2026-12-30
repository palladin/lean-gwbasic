import GWBasic.Proofs.Text.Expression.Symbols.Heap.Older

/-! Both the direct command buffer and the stored program are disjoint from the free heap interval. -/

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


theorem apart (src : SourceAt w shadow r s loc lines last)
    (live : Live w env shadow pc s m p) :
    last+1 ≤ floor w ∨ 61440+(Statement.code r.origin).length = last := by
  cases src with
  | direct buf => exact .inr rfl
  | @stored pre post pos =>
    left
    have split : shadow.lines.flatMap record = (pre.map Row.encoded).flatMap record ++
          record r.origin.encoded ++ (post.map Row.encoded).flatMap record := by
        rw [pos.split,List.flatMap_append,List.map_cons,List.flatMap_cons,List.append_assoc]
    rw [floor,live.saved.table.used,←program_size,split,List.length_append,List.length_append,
      Entry.Store.Extended.record_length]
    change 1024 + ((pre.map Row.encoded).flatMap record).length + 2 + _ + 1 ≤ _
    omega

theorem away (src : SourceAt w shadow r s loc lines last)
    (live : Live w env shadow pc s m p) (id : Label r last ptr sym) :
    ptr+sym.name.length ≤ floor w ∨ 61440 ≤ ptr := by
  obtain ⟨_,_,le,_⟩ := id.read src live
  rcases apart src live with stored|direct
  · exact .inl (by omega)
  obtain ⟨pre,post,body,addr⟩ := id.address
  rw [body,List.length_append,List.length_append] at direct
  exact .inr (by omega)

theorem Patch.source (h : Patch s t i j) (hi : j ≤ 61324)
    (src : SourceAt w shadow r s loc lines last) : SourceAt w shadow r t loc lines last := by
  cases src with
  | direct buf =>
    have := Statement.code_bound r.origin
    exact .direct (h.keep buf (by rw [List.length_append,List.length_singleton];omega) (.inr (by omega)))
  | stored pos base mode num =>
    exact .stored pos ((h.reg _ (by decide)).trans base) ((h.reg _ (by decide)).trans mode)
      ((h.reg _ (by decide)).trans num)

theorem Patch.cursor (h : Patch s t i j) (lo : floor w ≤ i) (hi : j ≤ 61324)
    (src : SourceAt w shadow r s loc lines last) (live : Live w env shadow pc s m p)
    (input : Input r xs) (cur : Cursor last (packed xs) s) :
    Cursor last (packed xs) t := by
  have limit := cur.fits
  have len := cur.size
  refine ⟨limit,len,h.keep cur.data ?_ ?_,(h.reg _ (by decide)).trans cur.ptr,
    (h.reg _ (by decide)).trans cur.head⟩
  · rw [List.length_append,List.length_singleton];omega
  rw [List.length_append,List.length_singleton]
  rcases apart src live with stored|direct
  · exact .inl (by omega)
  obtain ⟨pre,eq⟩ := input.suffix.trans r.suffix
  rw [Statement.code,←eq,List.flatMap_append,List.length_append] at direct
  unfold packed
  exact .inr (by omega)

theorem Patch.stored (h : Patch s t i j) (lo : floor w ≤ i) (live : Live w env shadow pc s m p) :
    Stored shadow t := by
  have mem := live.stored
  have high : 1024 ≤ i := by unfold floor at lo;omega
  refine ⟨mem.capacity,(h.reg _ (by decide)).trans mem.current,.inr ?_,?_,
    h.keep mem.idle (by decide) (.inl (by simp;omega)),mem.typed,?_⟩
  · rw [h.reg _ (by decide),←program_size];exact live.limit
  · rw [floor,live.saved.table.used] at lo
    have := mem.capacity
    exact h.keep mem.listing (by rw [program_size];omega) (.inl (by rw [program_size];omega))
  intro l k
  have bound : (valueBytes (Interactive.scalar shadow l k)).length ≤ 8 := by
    cases Interactive.scalar shadow l k <;> simp [valueBytes,littleEndian]
  apply h.keep (mem.values l k) <;> cases k <;> simp only [slot] at * <;> omega

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
