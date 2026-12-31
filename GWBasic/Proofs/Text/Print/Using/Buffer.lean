import GWBasic.Proofs.Text.Print.Using.Remaining
import GWBasic.Proofs.Text.Print.Number

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Scratch)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i : Nat} {pc : Int64} {bs : List UInt8}
  {b : UInt8} {rs : List XReg} {cs : List Char} {c : Char} {d : MachineData} {p : Word}

/-! Resolve each register instruction in the fixed field rendering loop against the linked image. -/

verify_text L.renderField .. L.fieldPut_4
verify_text L.fieldPut_12 .. L.fieldPut_32
verify_text L.fieldPut_40 .. L.fieldMore_16
verify_text L.fieldLength .. L.fieldLength
verify_text L.fieldLength_8 .. L.fieldLength_24
verify_text L.fieldLength_32 .. L.fieldPad_4
verify_text L.fieldPad_12 .. L.fieldPad_20

/-! A field grows backwards below address 64640. Check the actual STRB through X19 and preserve every byte below the scratch region. -/

section
open ImageIndex (opcode codeSize)
open Entry (Writes)

theorem write (h : At n pc s m) (pos : s.get .X19 = .ofNat 64 i) (fit : i < 65536)
    (value : CPU.byte (s.get .X0) = b) (gas : Nat)
    (ins : opcode pc = ⟨.W32,.STRB XReg.X0 (Expression.Temps.field 0 .X19)⟩ := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.write (.ofNat 64 i) b) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have rep : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have run : Machine.cpu ImageIndex.code.labels ⟨m.data,pc⟩ (opcode pc) =
      .ok ⟨Expression.Symbols.Heap.store m.data i [b],pc+4⟩ := by
    rw [ins]
    apply Expression.Temps.storeByte (base:=.X19) (off:=0) rep _ value
      ⟨_,Expression.Symbols.Heap.single rep fit rfl⟩
    rw [pos,show BitVec.ofInt 64 (0:Int64).toInt = 0#64 by decide,BitVec.add_zero]
  have updated := Expression.Symbols.Heap.data rep (p:=i) (Writes.byte b) fit ⟨rfl,rfl,rfl⟩
  have kept := Expression.Symbols.Heap.upper (bs:=[b]) (p:=i) m.data fit
  exact ⟨_,⟨Zero.represents h.rep updated rfl valid,h.area.upper kept⟩,kept,
    Zero.internal gas h.rep run bound (by rw [ins];exact nofun)⟩

end

/-! Each stored byte extends the suffix on its left. The result is a buffer that can be passed directly to displayBytes. -/

open Entry (Writes)
open Expression.Builtin.Str (fixed)

variable {a : CPU.State}

abbrev Safe (s t : CPU.State) := Scratch 64000 s t fixed

def offset (cs : List Char) := 64640-cs.length

structure Suffix (s : CPU.State) (cs : List Char) : Prop where
  data : bytesAt s (offset cs) (cs.map (fun c => c.toNat.toUInt8))
  bytes : ∀ c ∈ cs, c.toNat ≤ 255

theorem Suffix.same (h : Suffix s cs) (eq : t.mem = s.mem) : Suffix t cs :=
  ⟨h.data.same eq,h.bytes⟩

theorem Suffix.buffer (h : Suffix s cs) (short : cs.length ≤ 128)
    (rep : CPU.DataRep s d) : Buffer d (.ofNat 64 (offset cs)) cs := by
  refine ⟨h.bytes,?_⟩
  intro i hi
  rw [←BitVec.ofNat_add]
  have low : (BitVec.ofNat 64 (offset cs+i)).toNat < 65536 := by
    rw [BitVec.toNat_ofNat,offset];omega
  refine ⟨by omega,?_⟩
  have data := h.data i (by simpa using hi)
  rw [List.getElem_map] at data
  exact Expression.Symbols.Heap.single rep (by unfold offset;omega) data

theorem dec (short : cs.length < 128) :
    BitVec.ofNat 64 (offset cs) - 1 = .ofNat 64 (offset (c::cs)) := by
  have eq : offset cs = offset (c::cs) + 1 := by simp only [offset,List.length_cons];omega
  rw [eq,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem Suffix.push (h : Suffix s cs) (short : cs.length < 128)
    (small : c.toNat ≤ 255) :
    Suffix (s.write (.ofNat 64 (offset (c::cs))) c.toNat.toUInt8) (c::cs) := by
  have ptr : offset (c::cs) + 1 = offset cs := by simp only [offset,List.length_cons];omega
  have wr : Writes s (s.write (.ofNat 64 (offset (c::cs))) c.toNat.toUInt8)
      (offset (c::cs)) [c.toNat.toUInt8] [] := Writes.byte _
  have fit : offset (c::cs) + [c.toNat.toUInt8].length ≤ 65536 := by simp [offset];omega
  refine ⟨bytesAt.cons.mpr ⟨(bytesAt.cons.mp (wr.bytes fit)).1,?_⟩,?_⟩
  · rw [ptr]
    exact wr.preserve fit h.data (by rw [List.length_map,offset];omega) (.inr (by simp [ptr]))
  · simpa using And.intro small h.bytes

theorem stored (h : At n pc s m) (buf : Suffix s cs) (short : cs.length < 128)
    (pos : s.get .X19 = .ofNat 64 (offset (c::cs))) (small : c.toNat ≤ 255)
    (val : CPU.byte (s.get .X0) = c.toNat.toUInt8) (gas : Nat)
    (ins : ImageIndex.opcode pc = ⟨.W32,.STRB XReg.X0 (Expression.Temps.field 0 .X19)⟩ := by rfl)
    (bound : index pc < ImageIndex.codeSize := by decide +kernel)
    (valid : addressOK ImageIndex.codeSize (pc+4) := by decide +kernel) :
    ∃ t u, Safe s t ∧ (∀ r, t.get r = s.get r) ∧ Suffix t (c::cs) ∧ At n (pc+4) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨u,last,kept,eq⟩ := write h pos (by unfold offset;omega) val gas ins bound valid
  refine ⟨s.write (.ofNat 64 (offset (c::cs))) c.toNat.toUInt8,u,?_,fun _ => rfl,buf.push short small,last,kept,eq⟩
  exact Scratch.writes (rs:=[]) (a:=offset (c::cs)) (Writes.byte c.toNat.toUInt8) (by simp only [offset,List.length_cons];omega)
    (by simp only [offset,List.length_singleton];omega)

end GWBasic.Proofs.Text.Print.Using
