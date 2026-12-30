import GWBasic.Proofs.Text.Expression.Builtin.String

/-! A nonnegative integer result uses type 2, a clear exponent and a clear sign. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)
variable {c : Context st dst f} {target : Int64}
variable {done : Action.Done Datum} {x : String} {i : Word}


verify_text L.functionInteger .. L.functionInteger_8

theorem integer (h : Top w env shadow r loc lines last target c.stack n xs textpc%L.functionInteger s m)
    (value : s.get .X17 = .ofNat 64 a) (small : a < 32768) (gas : Nat) :
    ∃ t u, Waiting w env shadow r loc lines last c n xs textpc%L.functionDone t u ∧
      ValueAt st.floor n t u.data (Datum.int a) ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let q := s.put .X15 2
  let z := q.put .X14 0
  let t := z.put .X23 0
  have fr : Frame s t [.X23,.X14,.X15] :=
    ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  obtain ⟨b,hb,kb,x⟩ := h.machine.step (textstep%L.functionInteger s) (gas+2)
  obtain ⟨d,hd,kd,y⟩ := hb.step (textstep%L.functionInteger_4 q) (gas+1)
  obtain ⟨u,last',ku,eq⟩ := hd.step (textstep%L.functionInteger_8 z) gas
  have high := (kb.trans kd).trans ku
  have conv : a.toInt16.toInt = (a : Int) := by
    have eq : a.toInt16.toUInt16.toNat = a := Nat.mod_eq_of_lt (by omega : a < 65536)
    rw [Entry.Packed.int16,eq,ite_eq_left small]
  have holds : Holds t (.integer a.toInt16) := by
    refine ⟨?_,?_,?_⟩
    · simp [t,get_put,Spec.Value.negative,Entry.Packed.signWord,Int16.lt_iff_toInt_lt,conv]
    · simp [t,z,q,get_put]
    · rw [fr.reg _ (by decide),value,conv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  exact ⟨t,u,Waiting.ofTop h fr last' (.upper high) (by omega) (by omega),
    ⟨.num holds,fun _ e => nomatch e⟩,x.trans (y.trans eq)⟩

theorem widen (a : Nat) (small : a < 256) : CPU.widen a.toUInt8 = .ofNat 64 a := by
  rw [Entry.Packed.widen_nat,show a.toUInt8.toNat = a from Nat.mod_eq_of_lt small]

theorem lengthByte (h : Top w env shadow r loc lines last target st n xs pc s m)
    (slot : StringAt m.data i x) (ptr : s.get .X17 = address i) (reg : XReg)
    (gas : Nat) (ins : ImageIndex.opcode pc = ⟨.W32,.LDRB reg (Block.atReg .X17)⟩ := by rfl)
    (ok : AArch64.ordinary reg := by decide)
    (bound : index pc < ImageIndex.codeSize := by decide +kernel)
    (next : addressOK ImageIndex.codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put reg (CPU.widen x.length.toUInt8)) u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have read : Mem.loadBytes m.data.dmem (CPU.val m.data .X17) 1 = some [x.length.toUInt8] := by
    rw [h.machine.rep.state.data.values];exact ptr.symm ▸ slot.length
  exact h.machine.assign (by rw [ins];exact Block.byteLoad reg .X17 read) gas ok bound next (by rw [ins];exact nofun)

end Builtin

end GWBasic.Proofs.Text.Expression
