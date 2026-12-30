import GWBasic.Proofs.Text.Expression.Symbols.Heap.Copy

/-! Write the predecessor pointer, type tag, rank, length and two extents. Byte five is unused padding. -/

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


def prefixBytes (sym : Symbol) (ix : List Nat) (rows : List Binding) :=
  littleEndian (Variables.address rows) 2 ++ [codeOf sym,ix.length.toUInt8,sym.name.length.toUInt8]

def dimensionsBytes (ix : List Nat) :=
  littleEndian (sub ix 0 + 1) 2 ++ littleEndian (sub ix 1 + 1) 2

theorem prefixLen : (prefixBytes sym ix rows).length = 5 := rfl
theorem dimsLen : (dimensionsBytes ix).length = 4 := rfl

theorem prefixStores (h : At n textpc%L.haveTop_24 s m)
    (q : Query ptr dim sym ix s) (lim : Indices ix) (len : sym.name.length ≤ 40)
    (base : s.get .X27 = .ofNat 64 p) (old : s.get .X22 = .ofNat 64 (Variables.address rows))
    (fit : p+10 ≤ 65536) (gas : Nat) :
    ∃ t u, Writes s t p (prefixBytes sym ix rows) [] ∧ At n textpc%L.haveTop_40 t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,l,wa,hl,kl,el⟩ := store16 h base .X22 0 (by omega) old (smaller rows) (gas+3)
  have addr := (wa.reg _ (by decide)).trans base
  have ty : CPU.byte (a.get .X15) = codeOf sym := by
    rw [wa.reg _ (by decide),q.kind,←widenCode,byte_widen]
  obtain ⟨b,hb,kb,eb⟩ := store8 hl addr .X15 2 (by omega) ty (gas+2)
  have rank : CPU.byte (a.get .X7) = ix.length.toUInt8 := by
    rw [wa.reg _ (by decide),q.rank,←fieldByte ix.length (by have := lim.1;omega),byte_widen]
  obtain ⟨c,hc,kc,ec⟩ := store8 hb addr .X7 3 (by omega) rank (gas+1)
  have length : CPU.byte (a.get .X8) = sym.name.length.toUInt8 := by
    rw [wa.reg _ (by decide),q.length,←fieldByte _ len,byte_widen]
  obtain ⟨u,last',ku,eu⟩ := store8 hc addr .X8 4 (by omega) length gas
  exact ⟨_,u,wa.join ((Writes.byte _).join ((Writes.byte _).join (Writes.byte _))),last',
    kl.trans (kb.trans (kc.trans ku)),el.trans (eb.trans (ec.trans eu))⟩

theorem storeDimensions (h : At n textpc%L.haveTop_40 s m) (amt : Amount sym ix s) (lim : Indices ix)
    (base : s.get .X27 = .ofNat 64 p) (fit : p+10 ≤ 65536) (gas : Nat) :
    ∃ t u, Writes s t (p+6) (dimensionsBytes ix) [] ∧ At n textpc%L.haveTop_48 t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,l,wa,hl,kl,el⟩ := store16 h base .X20 6 (by omega) amt.width
    (by have := sub_bound lim 0;omega) (gas+1)
  obtain ⟨t,u,wt,hu,ku,eu⟩ := store16 hl ((wa.reg _ (by decide)).trans base) .X21 8 (by omega)
    ((wa.reg _ (by decide)).trans amt.height) (by have := sub_bound lim 1;omega) gas
  exact ⟨t,u,wa.join wt,hu,kl.trans ku,el.trans eu⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
