import GWBasic.Proofs.Text.Expression.Symbols.Heap.Loop

/-! Type, array status, spelling length and characters implement the specification’s lookup key. -/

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


def keyOf (sym : Symbol) (ix : List Nat) (row : Binding) : Bool :=
  row.name == sym && (!row.dimensions.isEmpty) == (!ix.isEmpty)

theorem chars_injective {a b : String}
    (sa : ∀ c ∈ a.toList, c.toNat ≤ 126) (sb : ∀ c ∈ b.toList, c.toNat ≤ 126) :
    chars a = chars b ↔ a=b := by
  refine ⟨fun eq => ?_,by rintro rfl;rfl⟩
  have inv (s : String) (small : ∀ c ∈ s.toList, c.toNat ≤ 126) :
      (chars s).map (fun b => Char.ofNat b.toNat) = s.toList := by
    rw [chars,List.map_map]
    refine List.map_congr_left (g:=id) ?_ |>.trans (List.map_id _)
    intro c mem
    have := small c mem
    change Char.ofNat (c.toNat % 256) = c
    rw [Nat.mod_eq_of_lt (by omega),Char.ofNat_toNat]
  have e := (inv a sa).symm.trans ((congrArg _ eq).trans (inv b sb))
  simpa using congrArg String.ofList e

theorem key_iff (rec : Record s row older) (id : Label r last ptr sym) :
    keyOf sym ix row = true ↔ tag row.name.kind = tag sym.kind ∧
      (row.dimensions.length = 0 ↔ ix.length = 0) ∧ row.name.name.length = sym.name.length ∧
      chars sym.name = chars row.name.name := by
  rw [keyOf, Bool.and_eq_true,beq_iff_eq,beq_iff_eq,code_eq,chars_injective id.chars rec.fields.2.2.1]
  have empty : (!row.dimensions.isEmpty) = (!ix.isEmpty) ↔
      (row.dimensions.length=0 ↔ ix.length=0) := by
    cases row.dimensions <;> cases ix <;> simp
  rw [empty]
  constructor
  · rintro ⟨eq,arr⟩
    rw [eq]
    exact ⟨rfl,arr,rfl,rfl⟩
  · rintro ⟨ty,arr,_,name⟩
    have pair (x y : Symbol) (a : x.kind = y.kind) (b : y.name = x.name) : x=y := by
      cases x;cases y;exact Symbol.mk.injEq .. |>.mpr ⟨b.symm,a⟩
    exact ⟨pair _ _ ty name,arr⟩

theorem fieldByte (i : Nat) (lt : i ≤ 40) : CPU.widen i.toUInt8 = .ofNat 64 i := by
  rw [Entry.Packed.widen_nat,show i.toUInt8.toNat = i from Nat.mod_eq_of_lt (by omega : i < 256)]

theorem widthEq (a b : Nat) (ha : a ≤ 40) (hb : b ≤ 40) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a=b := by
  rw [←BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem Record.kind (rec : Record s row older) :
    s.read (.ofNat 64 (start row older+2)) = codeOf row.name :=
  rec.header 2 (by simp [littleEndian])

theorem Record.rank (rec : Record s row older) :
    s.read (.ofNat 64 (start row older+3)) = row.dimensions.length.toUInt8 :=
  rec.header 3 (by simp [littleEndian])

theorem Record.length (rec : Record s row older) :
    s.read (.ofNat 64 (start row older+4)) = row.name.name.length.toUInt8 :=
  rec.header 4 (by simp [littleEndian])

theorem Record.link (rec : Record s row older) :
    bytesAt s (start row older) (littleEndian (Variables.address older) 2) :=
  (bytesAt.append.mp rec.header).1

theorem Record.same (rec : Record s row older) (mem : t.mem = s.mem) : Record t row older := by
  have eq : view t = view s := by funext i;simp only [view,CPU.State.read,mem]
  exact ⟨rec.fits,eq.symm ▸ rec.fields⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
