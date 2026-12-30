import GWBasic.Proofs.Text.NumericInput.Scan

/-! The optional prompt occupies a contiguous part of the unmodified statement. X3 remembers its first character while X5 finds its end. -/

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

structure Quoted (s : CPU.State) (txt : String) : Prop where
  range : ∃ i, 1024 ≤ i ∧ i+(encoded txt).length < 65536 ∧ bytesAt s i (encoded txt) ∧
    s.get .X3 = .ofNat 64 i ∧ s.get .X5 = .ofNat 64 (i+(encoded txt).length)

theorem Quoted.keep {rs} (h : Quoted s prompt) (fr : Frame s t rs)
    (lo : XReg.X3 ∉ rs := by decide) (hi : XReg.X5 ∉ rs := by decide) : Quoted t prompt := by
  obtain ⟨i,low,high,mem,a,b⟩ := h.range
  exact ⟨i,low,high,mem.same fr.mem,(fr.reg _ lo).trans a,(fr.reg _ hi).trans b⟩

theorem Quoted.asPrompt (q : Bool) (h : Quoted s prompt) (ch : s.get .X6 = CPU.widen (marker q)) :
    Prompt s (message prompt q) := by
  obtain ⟨i,lo,hi,mem,a,b⟩ := h.range
  refine ⟨i,_,q,.inr lo,hi,mem,a,b,?_,?_⟩
  · rw [ch];cases q <;> rfl
  · cases q <;> simp [message,Entry.encoded_append]
    rfl

verify_text L.inputCmd_32 .. L.inputCmd_36

abbrev quoteRegs : List XReg := .X3 :: scanRegs

theorem locate (span : Span cs closed ys)
    (cur : Cursor last (34 :: (charBytes cs ++ packed (ending closed ys))) s)
    (lo : 1024 ≤ last - (34 :: (charBytes cs ++ packed (ending closed ys))).length) :
    ∃ t, Frame s t quoteRegs ∧ Quoted t (String.ofList cs) ∧
      t.get .X5 = .ofNat 64 (last - (packed (ending closed ys)).length) ∧
      Path (8+8*cs.length) textpc%L.inputCmd_32 s
        (if closed then textpc%L.promptSuffix else textpc%L.syntax) t := by
  let i := last - (34 :: (charBytes cs ++ packed (ending closed ys))).length + 1
  have fit := cur.fits
  have n := cur.size
  have len : (charBytes cs).length = cs.length := List.length_map _
  rw [List.length_cons,List.length_append,len] at n
  have bound : 1024 ≤ i ∧ i + cs.length = last - (packed (ending closed ys)).length := by
    refine ⟨Nat.le_trans lo (Nat.le_succ _),?_⟩
    unfold i
    rw [List.length_cons,List.length_append,len];omega
  have mem : bytesAt s i (charBytes cs ++ (packed (ending closed ys) ++ [0])) := by
    rw [← List.append_assoc]
    exact (bytesAt.cons.mp cur.data).2
  obtain ⟨prefixMem,tail⟩ := bytesAt.append.mp mem
  have both : bytesAt s i (charBytes cs ++ [if closed then 34 else 0]) := by
    refine bytesAt.append.mpr ⟨prefixMem,bytesAt.cons.mpr ⟨?_,bytesAt.nil⟩⟩
    cases closed
    · obtain rfl := span.final rfl;exact (bytesAt.cons.mp tail).1
    · exact (bytesAt.cons.mp tail).1
  let a := (s.put .X3 (s.get .X4+1)).put .X5 (s.get .X4+1)
  have f : Frame s a quoteRegs := by unfold a;keep_registers
  have ptr : s.get .X4+1 = .ofNat 64 i := by rw [cur.ptr];unfold i;rw [BitVec.ofNat_add];rfl
  obtain ⟨t,fr,pos,path⟩ := scan (s:=a) span (both.same f.mem) (by omega) (by simp only [a,get_put,reduceCtorEq,ite_true,ite_false]; exact ptr)
  have all := f.trans (fr.weaken (by decide))
  refine ⟨t,all,⟨i,bound.1,?_⟩,by rw [pos,bound.2],?_⟩
  · rw [(LineInput.encodedPrompt span).1,len]
    exact ⟨by omega,prefixMem.same all.mem,(fr.reg _ (by decide)).trans (by simp only [a,get_put,reduceCtorEq,ite_true,ite_false]; exact ptr),pos⟩
  · have step := steps% L.inputCmd_32 .. L.inputCmd_36 from s
    rw [get_put,ite_eq_left rfl] at step
    exact (step.add path).extend (by omega)

end GWBasic.Proofs.Text.NumericInput
