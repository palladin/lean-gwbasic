import GWBasic.Proofs.Text.NumericInput.Source

/-! Read the prompt without emitting any characters. The first quote ends the scan and the line terminator without a closing quote leads to syntax error. -/

namespace GWBasic.Proofs.Text.NumericInput

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineState XReg)
open ImageIndex (opcode codeSize)
open Entry.Flow.Input (Intact Keeps Filtering normalized normalLine noSpaces)
open Answer (Resumed Parked)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t v : CPU.State}
  {m u y : MachineState} {pc dst : Int64} {gas n i j reserve : Nat}
  {line bs : List UInt8}
open Entry.Flow (packed size head splitArgs)
open Entry.Flow.Stack (savedBytes word)
open Entry.Flow renaming address → positionOf
open Control (SourceAt Tokens Tail)
open Spec (Code Token spaces Request)
open Statement (Fragment Cursor)
open Expression (Input args rest)
open Entry.Store.Extended (CodeOK)
open Spec.Session (lift)
open Entry (encoded output_match)
variable {xs ys zs : Code} {req : Request} {r : Fragment} {loc : Option Nat}
  {lines : List Spec.Line} {last : Nat} {P : Invariant} {pending : Spec.Pending}
open Entry.Flow.Assignment (name)
open Entry.Flow (space_free)
open Entry (leading)
open Defaults (alpha)
open Statement (delimiter)
variable {i' : Fin 26} {kind : Spec.NumericType} {prompt : String}
open Entry.Flow.Input (Prompt)
open Expression.Literal (quote Span charBytes ending)
open Expression (trimmed sameRest PointerAt)
open Entry.Flow (begins)
variable {cs : List Char} {closed : Bool}
open Expression (Path extendStep)
open Entry (compared compared_eq get_compared read_put)
open Control.Path (exec more)

verify_text L.promptEnd .. L.promptEnd_28

abbrev scanRegs : List XReg := [.X0,.X5,.X27]

theorem scan (span : Span cs closed ys)
    (buf : bytesAt s i (charBytes cs ++ [if closed then 34 else 0]))
    (fit : i+cs.length < 65536) (ptr : s.get .X5 = .ofNat 64 i) :
    ∃ t, Frame s t scanRegs ∧ t.get .X5 = .ofNat 64 (i+cs.length) ∧
      Path (6+8*cs.length) textpc%L.promptEnd s
        (if closed then textpc%L.promptSuffix else textpc%L.syntax) t := by
  induction cs generalizing i s with
  | nil =>
    have val := (bytesAt.cons.mp buf).1
    have p := steps% L.promptEnd .. L.promptEnd_12 from s
    simp only [get_put,ite_true,ptr,read_put,
      small_mask (by omega : i < 65536),val] at p
    cases closed with
    | false =>
      rw [ite_eq_left (by simp [compared_eq,get_put];rfl)] at p
      refine ⟨_,?_,?_,p.extend (by decide)⟩
      · keep_registers
      simp [get_put,get_compared,ptr]
    | true =>
      rw [ite_eq_right (by simp [compared_eq,get_put];decide)] at p
      have q := extendStep (extendStep p (textstep%L.promptEnd_16 _)) (textstep%L.promptEnd_20 _)
      rw [ite_eq_left (by simp [compared_eq,get_compared,get_put];rfl)] at q
      refine ⟨_,?_,?_,q⟩
      · keep_registers
      simp [get_put,get_compared,ptr]
  | cons c cs ih =>
    rw [List.length_cons] at fit ⊢
    obtain ⟨val,tail⟩ := bytesAt.cons.mp buf
    obtain ⟨nz,ne⟩ := LineInput.character (span.printable c (by simp)) (span.inside _ (by simp))
    have p := steps% L.promptEnd .. L.promptEnd_12 from s
    simp only [get_put,ite_true,ptr,read_put,
      small_mask (by omega : i < 65536),val] at p
    rw [ite_eq_right (by simp only [compared_eq,get_put,ite_true,beq_iff_eq];exact mt (Entry.Scan.byte_eq (v:=0)).mp nz)] at p
    have q := extendStep (extendStep p (textstep%L.promptEnd_16 _)) (textstep%L.promptEnd_20 _)
    rw [ite_eq_right (by simp only [compared_eq,get_compared,get_put,ite_true,beq_iff_eq];exact mt (Entry.Scan.byte_eq (v:=34)).mp ne)] at q
    have step := extendStep (extendStep q (textstep%L.promptEnd_24 _)) (textstep%L.promptEnd_28 _)
    let a := (s.put .X27 (.ofNat 64 i)).put .X0 (CPU.widen c.toNat.toUInt8)
    let b := compared (compared a .X0 0) .X0 34
    let u := b.put .X5 (b.get .X5 + 1)
    have fr : Frame s u scanRegs := by unfold u b a;keep_registers
    have pos : u.get .X5 = .ofNat 64 (i+1) := by
      simp [u,b,a,get_compared,get_put,ptr,BitVec.ofNat_add]
    obtain ⟨t,ft,ptr',path⟩ := ih span.tail (tail.same fr.mem) (by omega) pos
    rw [show i+1+cs.length = i+(cs.length+1) by omega] at ptr'
    exact ⟨t,fr.trans ft,ptr',(step.add path).extend (by omega)⟩

end GWBasic.Proofs.Text.NumericInput
