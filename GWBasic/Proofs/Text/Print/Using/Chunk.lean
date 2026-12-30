import GWBasic.Proofs.Text.Print.Using.Pattern

/-! Each display call consumes the address and length loaded by the preceding LDP. It may read from either the saved mask or the freshly written field. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}
open Expression.Calls (Space Slot)
open Spec.Text (Field)
variable {fmt : Field}

open ImageIndex (opcode codeSize)
variable {pat : Pattern} {off cols col : Nat} {str : String}


verify_text L.fieldOutput_8 .. L.fieldOutput_8
verify_text L.fieldOutput_16 .. L.fieldOutput_20
verify_text L.fieldOutput_28 .. L.fieldOutput_28
verify_text L.fieldOutput_36 .. L.fieldOutput_36
verify_text L.fieldOutput_44 .. L.fieldOutput_60
verify_text L.fieldOutput_68 .. L.usingNext_20
verify_text L.usingEnd_4 .. L.usingEnd_4

theorem chunk (h : At n pc s m) (stack : Space m.data sp) (off : Nat)
    (ptr : Slot m.data (sp+off) p) (len : Slot m.data (sp+off+8) (.ofNat 64 str.length))
    (data : Buffer m.data p str.toList) (short : str.length < 256)
    (bl : ∀ a, Block.atInstruction (pc+4) a = .ok (.internal,located textpc%L.displayBytes
      (a.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (op : opcode pc = Expression.Calls.ldp .X17 .X6 off := by rfl)
    (small : off < 2^63 := by decide)
    (code : index pc < codeSize := by decide +kernel)
    (next : addressOK codeSize (pc+4) := by decide +kernel)
    (plain : pc+4 ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ Frame s t byteRegs ∧ At n dst t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+8165) (.running none m) = output (rendered str.toList)
        (Console.cycle .terminal g (.running none u)) := by
  obtain ⟨b,hb,kb,eb⟩ := Expression.Calls.two h stack .X17 .X6 off ptr len (gas+8164) op
    (by decide) (by decide) small code next
  let a := (s.put .X17 p).put .X6 (.ofNat 64 str.length)
  have f : Frame s a byteRegs := (Frame.refl.put (by decide)).put (by decide)
  have buf : Buffer b.data (a.get .X17) str.toList := by
    rw [show a.get .X17 = p by simp [a,get_put]]
    exact data.keep (h.rep.state.data.pc s.pc) (hb.rep.state.data.pc a.pc) f.mem kb
  have fit : str.toList.length < 256 := by rw [String.length_toList]; exact short
  obtain ⟨j,eq⟩ := splitGas (gas+8164) (32*str.toList.length+4)
  obtain ⟨g,t,u,low,fr,last,k,run⟩ :=
    displayCall hb buf (by simp [get_put,String.length_toList]) fit (bl a) j plain
  exact ⟨g,t,u,by omega,f.trans fr,last,kb.trans k,by rw [eb,eq,run]⟩

theorem renderAppend (xs ys : List Char) :
    rendered (xs ++ ys) = rendered xs ++ rendered ys := by
  rw [rendered,List.map_append,String.ofList_append,Entry.encoded_append]
  rfl

end GWBasic.Proofs.Text.Print.Using
