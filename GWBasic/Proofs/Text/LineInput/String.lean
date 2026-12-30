import GWBasic.Proofs.Text.LineInput.Loop

/-! Publish the length after copying the characters. The resulting byte layout is the same one used by a string assignment. -/

namespace GWBasic.Proofs.Text.LineInput

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
open Interactive.Entry (Writes get_write read_put)
open Expression.Temps (At)
variable {line : List UInt8} {flag : UInt8} {v : CPU.State} {y : MachineState}
open ImageIndex (code poll linked)
open Expression.Symbols
open Interactive.Entry.Flow (packed head size splitArgs split_spaces space_free)
open Expression (args rest budget)
open Evaluation (Focus)
open Spec.Session (perform lift)
open Spec (Symbol Binding)
open Interactive.Entry.Store.Extended (CodeOK)
variable {sym : Symbol} {ix : List Nat} {row : Binding} {pos addr : Nat} {prompt : String}
open Entry.Flow.Assignment (regs)
open Entry (byte_widen)


def text (line : List UInt8) : String := String.ofList (line.map (Char.ofNat ·.toNat))

private theorem latin (b : UInt8) : (Char.ofNat b.toNat).toNat = b.toNat :=
  (by decide +kernel : ∀ b : UInt8, (Char.ofNat b.toNat).toNat = b.toNat) b

theorem typed (kind : sym.kind = none) (ok : LineOK line) : Assignment.Typed sym (.str (text line)) := by
  refine .text kind ?_ ?_
  · simpa [text] using (show line.length ≤ 255 from ok.bound)
  intro c mem
  simp only [text,String.toList_ofList,List.mem_map] at mem
  obtain ⟨b,mem,rfl⟩ := mem
  rw [latin];exact Nat.le_trans (ok.printable b mem).2 (by decide)

theorem bytes (line : List UInt8) : Assignment.payload (.str (text line)) = line.length.toUInt8 :: line := by
  simp [Assignment.payload,text,Variables.chars,List.map_map,Function.comp_def,latin]

theorem lengthByte (h : At n textpc%L.lineReady s m) (ptr : s.get .X19 = .ofNat 64 pos)
    (len : s.get .X20 = .ofNat 64 i) (fit : pos < 65536) (short : i ≤ 255) (gas : Nat) :
    ∃ u, At n textpc%L.lineReady_4 (s.write (.ofNat 64 pos) i.toUInt8) u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have rep : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have value : CPU.byte (s.get .X20) = i.toUInt8 := by
    rw [len,Entry.Packed.byte_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have run := Expression.Temps.storeByte (pc:=textpc%L.lineReady) (base:=.X19) (off:=0) rep
    (p:=.ofNat 64 pos) (by rw [ptr];exact BitVec.add_zero _) value ⟨_,Heap.single rep fit rfl⟩
  have updated := Heap.data rep (p:=pos) (Writes.byte i.toUInt8) fit ⟨rfl,rfl,rfl⟩
  have kept := Heap.upper (bs:=[i.toUInt8]) (p:=pos) m.data fit
  exact ⟨_,⟨Zero.represents (dst:=textpc%L.lineReady_4) h.rep updated rfl,h.area.upper kept⟩,
    kept,Zero.internal gas h.rep run⟩

theorem copy (h : At n textpc%L.lineByte s m) (src : bytesAt s 0 (line++[0])) (ok : LineOK line)
    (dst : s.get .X19 = .ofNat 64 pos) (idx : s.get .X20 = 0)
    (lo : 1024 ≤ pos) (fit : pos+256 ≤ 65536) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Writes s t pos (Assignment.payload (.str (text line))) regs ∧
      At n textpc%L.lineReady_4 t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+6*line.length+3) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have bound : line.length ≤ 255 := ok.bound
  obtain ⟨k,q,a,left,wr,ha,ptr,len,ka,ea⟩ := loop (i:=0) h src dst idx lo fit (by omega) ok.printable (gas+1)
  rw [Nat.zero_add] at len
  obtain ⟨g,rfl⟩ := splitGas k 1
  obtain ⟨u,last,ku,eu⟩ := lengthByte ha ptr len (by omega) bound g
  rw [bytes,show gas+6*line.length+3 = gas+1+6*line.length+2 by omega,ea,eu]
  exact ⟨g,_,_,by omega,prepend wr (by omega) _,last,ka.trans ku,rfl⟩

end GWBasic.Proofs.Text.LineInput
