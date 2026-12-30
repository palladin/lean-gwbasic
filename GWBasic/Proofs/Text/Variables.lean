import GWBasic.Proofs.Text.Persistent

/-! Binding records grow down from 61324. The 26 default type bytes
are independent of both the scalar banks and the binding list. -/

namespace GWBasic.Proofs.Text

open AArch64 Interactive
open Kraken.AArch64 (MachineData MachineState)

namespace Variables

abbrev View := Nat → UInt8

def view (s : CPU.State) : View := fun i =>
  if 1024 ≤ i ∧ i < 61440 then s.read (.ofNat 64 i) else 0

def contains (mem : View) (start : Nat) (bs : List UInt8) :=
  ∀ i (h : i < bs.length), mem (start+i) = bs[i]

def chars (s : String) := s.toList.map (·.toNat.toUInt8)

def cell (mem : View) (addr : Nat) (sym : Spec.Symbol) : Spec.Datum → Prop
  | .num v => sym.kind = some v.kind ∧ contains mem addr (valueBytes (storageValue v))
  | .str text => sym.kind = none ∧ text.length ≤ 255 ∧ (∀ c ∈ text.toList, c.toNat ≤ 255) ∧
      contains mem addr (text.length.toUInt8 :: chars text)

def occupied (ls : List Spec.Binding) := (ls.map Spec.Binding.size).sum

def address (ls : List Spec.Binding) :=
  if ls.isEmpty then 0 else 61324 - occupied ls

/-- Only fields read by the interpreter are prescribed. Padding
between the name and the cells can contain old record bytes. -/
def entry (mem : View) (b : Spec.Binding) (older : List Spec.Binding) : Prop :=
  let p := address (b :: older)
  let kind := if b.name.kind.isNone then 1 else b.name.size.toUInt8
  let dims := b.dimensions
  0 < b.name.name.length ∧ b.name.name.length ≤ 40 ∧
  (∀ c ∈ b.name.name.toList, c.toNat ≤ 126) ∧
  dims.length ≤ 2 ∧ (∀ n ∈ dims, 1 ≤ n ∧ n ≤ 32768) ∧ b.cells.size = dims.prod ∧
  contains mem p (littleEndian (address older) 2 ++ [kind, dims.length.toUInt8, b.name.name.length.toUInt8]) ∧
  contains mem (p+6) (littleEndian (dims[0]?.getD 1) 2 ++ littleEndian (dims[1]?.getD 1) 2) ∧
  contains mem (p+10) (chars b.name.name) ∧
  ∀ i (h : i < b.cells.size), cell mem (p+56+i*b.name.size) b.name b.cells[i]

def entries (mem : View) : List Spec.Binding → Prop
  | [] => True
  | b :: rest => entry mem b rest ∧ entries mem rest

/-- Array and scalar namespaces are separate. A successful lookup
selects a single record even when the value expression adds names. -/
def key (b : Spec.Binding) := (b.name,!b.dimensions.isEmpty)

def Unique (rows : List Spec.Binding) := (rows.map key).Nodup

theorem absent {env : Spec.Environment} {sym : Spec.Symbol} {array : Bool} :
    env.lookup sym array = none ↔ (sym,array) ∉ env.bindings.map key := by
  rw [Spec.Environment.lookup,List.find?_eq_none]
  simp [List.mem_map,key]

theorem Unique.add {env : Spec.Environment} {b : Spec.Binding} (old : Unique env.bindings)
    (fresh : env.lookup b.name (!b.dimensions.isEmpty) = none) : Unique (b::env.bindings) :=
  List.nodup_cons.mpr ⟨absent.mp fresh,old⟩

def typeDefaults (env : Spec.Environment) (s : CPU.State) :=
  ∀ i : Fin 26, s.read (.ofNat 64 (912+i.val)) =
    if env.doubles.contains (Char.ofNat (65+i.val)) then 8 else 0

end Variables

open Variables

structure Variables (env : Spec.Environment) (s : CPU.State) (d : MachineData) : Prop where
  head : HasWord d 65952 (address env.bindings)
  segment : HasWord d 65976 (env.segment.elim 0 Nat.succ)
  types : Variables.typeDefaults env s
  bindings : entries (view s) env.bindings
  segmentBound : env.segment.getD 4096 < 65536
  unique : Unique env.bindings

variable {env : Spec.Environment} {s v : CPU.State} {d e : MachineData}

theorem Variables.slots (h : Variables env s d) : Zero.Slots d :=
  ⟨⟨_,h.head⟩,⟨_,h.segment⟩⟩

theorem Variables.boot : Variables {} Ready.initial Console.workspace.data := by
  refine ⟨HasWord.boot _ (by decide), HasWord.boot _ (by decide), ?_, trivial, by decide,.nil⟩
  intro i
  simp [Ready.initial, CPU.State.read, CPU.State.put]

theorem Variables.keep (h : Variables env s d)
    (low : ∀ i, 912 ≤ i → i < 61440 → v.read (.ofNat 64 i) = s.read (.ofNat 64 i))
    (head : Mem.loadBytes e.dmem 65952 8 = Mem.loadBytes d.dmem 65952 8)
    (segment : Mem.loadBytes e.dmem 65976 8 = Mem.loadBytes d.dmem 65976 8) :
    Variables env v e := by
  have eq : view v = view s := by
    funext i
    unfold view
    split
    · rename_i hi; exact low _ (Nat.le_trans (by decide : 912 ≤ 1024) hi.1) hi.2
    · rfl
  refine ⟨head.trans h.head,segment.trans h.segment,fun i => ?_,eq.symm ▸ h.bindings,h.segmentBound,h.unique⟩
  exact (low _ (by omega) (by omega)).trans (h.types i)

theorem Variables.clear (env : Spec.Environment) (zero : Zero.Empty e)
    (defaults : bytesAt v 912 Zero.defaults) : Variables env.clear v e := by
  refine ⟨zero.names, zero.segment, ?_, trivial, by change 4096 < 65536;decide,.nil⟩
  intro i
  have eq : Zero.defaults = List.replicate 32 0 := by decide
  rw [eq] at defaults
  have read := defaults i (by simp; omega)
  rw [List.getElem_replicate] at read
  exact read

end GWBasic.Proofs.Text
