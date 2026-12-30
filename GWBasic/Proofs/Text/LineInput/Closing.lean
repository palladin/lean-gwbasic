import GWBasic.Proofs.Text.LineInput.Scan

/-! Each ordinary prompt character costs five instructions. A closing quote ends the scan at the same token as the source parser. -/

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
open Entry.Flow.Stack (savedBytes)
open Entry.Flow renaming address → positionOf
open Answer (Resumed Parked)
open Entry.Flow.Stack.Extended (region saveCursor)
open Control.Stack (siteOf siteBounds buffer origin updateOrigin Kept)
open Entry (encoded output_match)
open Expression (Caller)
open Evaluation (focus)
open Statement (normalized handler body Command)
open Record (unpack)
variable {raw tail zs : Code}
open Expression.Literal (quote Span charBytes)
open Expression (trimmed sameRest)
open Expression.Temps (skipCost)
open Evaluation (bound skipBound skipNext)
open Entry.Flow (begins)
variable {cs : List Char} {closed : Bool}
open Expression (PointerAt)
open Expression.Literal (ending)
open Interactive.Entry.Store (printable_byte)
open Control.Path (nextRegs)


theorem character {c : Char} (ok : Entry.Store.Printable c) (inside : c ≠ '"') :
    c.toNat.toUInt8 ≠ 0 ∧ c.toNat.toUInt8 ≠ 34 := by
  have eq := printable_byte ok
  constructor
  · intro zero
    rw [zero] at eq
    have := ok.1
    change 0 = c.toNat at eq
    omega
  · intro stop
    rw [stop] at eq
    exact inside (Char.ext (UInt32.toNat_inj.mp eq.symm))

theorem scan (h : At n textpc%L.promptByte_4 s m)
    (cur : PointerAt last (charBytes cs ++ packed (ending closed ys)) s)
    (span : Span cs closed ys) (gas : Nat) :
    ∃ k t u, gas ≤ k ∧ Frame s t scanRegs ∧ At n (if closed then textpc%L.lineSuffix else textpc%L.syntax) t u ∧
      PointerAt last (packed (ending closed ys)) t ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+5*cs.length+4) (.running none m) = Console.cycle .terminal k (.running none u) := by
  induction cs generalizing s m with
  | nil =>
    cases closed with
    | false =>
      obtain rfl := span.final rfl
      obtain ⟨t,u,fr,last',_,ku,eu⟩ := scanByte h cur (gas+2)
      rw [ite_eq_left (by rfl)] at last'
      exact ⟨_,_,_,Nat.le_add_right _ _,fr.weaken (by decide),last',cur.keep fr,ku,eu⟩
    | true =>
      obtain ⟨t,a,fr,ha,byte,ka,ea⟩ := scanByte h cur (gas+2)
      rw [ite_eq_right (by exact nofun)] at ha
      obtain ⟨q,u,fq,hu,ku,eu⟩ := quoteTest (b:=34) ha byte gas
      rw [ite_eq_left rfl] at hu
      exact ⟨gas,q,u,Nat.le_refl _,(fr.weaken (by decide)).trans (fq.weaken (by decide)),hu,
        (cur.keep fr).keep fq,ka.trans ku,ea.trans eu⟩
  | cons c cs ih =>
    let k := gas+5*cs.length+4
    change PointerAt last (c.toNat.toUInt8 :: (charBytes cs ++ packed (ending closed ys))) s at cur
    obtain ⟨nz,plain⟩ := character (span.printable c (by simp)) (span.inside c (by simp))
    obtain ⟨v,a,fr,ha,byte,ka,ea⟩ := scanByte h cur (k+3)
    rw [List.headD_cons,ite_eq_right nz] at ha
    obtain ⟨q,d,fq,hd,kd,ed⟩ := quoteTest (b:=c.toNat.toUInt8) ha byte (k+1)
    rw [ite_eq_right plain] at hd
    obtain ⟨z,e,fz,he,next,ke,ee⟩ := scanStep hd ((cur.keep fr).keep fq) k
    obtain ⟨g,t,u,left,ft,last',ptr,ku,eu⟩ := ih he next span.tail
    have frame : Frame s z scanRegs :=
      ((fr.weaken (by decide)).trans (fq.weaken (by decide))).trans (fz.weaken (by decide))
    rw [List.length_cons,show gas+5*(cs.length+1)+4 = k+3+2 by unfold k;omega]
    exact ⟨g,t,u,left,frame.trans ft,last',ptr,ka.trans (kd.trans (ke.trans ku)),
      ea.trans (ed.trans (ee.trans eu))⟩

theorem encodedPrompt (span : Span cs closed ys) :
    encoded (String.ofList cs) = charBytes cs ∧ 34 ∉ charBytes cs := by
  induction cs with
  | nil => exact ⟨rfl,by simp [charBytes]⟩
  | cons c cs ih =>
    obtain ⟨bytes,clear⟩ := ih span.tail
    have ok := span.printable c (by simp)
    have ne := (character ok (span.inside _ (by simp))).2
    rw [String.ofList_cons,Entry.encoded_append,Entry.Display.singleton ok.2,bytes]
    exact ⟨rfl,fun mem => (List.mem_cons.mp mem).elim (Ne.symm ne) clear⟩

end GWBasic.Proofs.Text.LineInput
