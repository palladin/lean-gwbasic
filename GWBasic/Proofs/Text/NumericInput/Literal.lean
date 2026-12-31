import GWBasic.Proofs.Text.NumericInput.Prompt
import GWBasic.Proofs.Interactive.Input.Parse
import GWBasic.Proofs.Text.LineInput.Closing

namespace GWBasic.Proofs.Text.NumericInput

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put)
open Kraken.AArch64 (MachineState XReg)
open Entry.Flow (packed size begins)
open Control (Tokens)
open Spec (Code spaces Request)
open Statement (Fragment Cursor)
open Expression (Input args rest trimmed sameRest)
open Entry (encoded)
open Entry.Flow.Input (Prompt)
open Expression.Literal (quote Span charBytes ending)

variable {s t v : CPU.State} {u : MachineState} {n i : Nat} {line : List UInt8} {ys : Code}
  {r : Fragment} {loc : Option Nat} {lines : List Spec.Line} {last : Nat} {prompt : String}
  {cs : List Char} {closed : Bool}

/-! The prompt parser accepts a semicolon or comma after a closed string. A missing quote or separator fails before the program can ask for an answer. -/

def clause (loc : Option Nat) (lines : List Spec.Line) (ys : Code) :=
  Spec.inputRequest (args ys) ⟨loc,rest ys,lines⟩

theorem plain (no : ¬begins quote (args ys)) :
    clause loc lines ys = request "? " loc lines ys := by
  rw [clause,Spec.inputRequest]
  · simp [request]
    cases Spec.targets (args ys) <;> rfl
  · exact fun tail e => no ⟨tail,e⟩

def separator (msg : String) (loc : Option Nat) (lines : List Spec.Line) (ys : Code) :=
  let make := fun text tail => (Spec.targets (spaces tail)).map fun names =>
    Request.mk text names ⟨loc,rest ys,lines⟩
  match args ys with
  | .char ';' :: tail => make (msg ++ "? ") tail
  | .char ',' :: tail => make msg tail
  | _ => none

theorem quoted (span : Span cs closed ys) (valid : Tokens ys) :
    clause loc lines (quote :: Expression.Literal.text cs closed ys) =
      if closed then separator (String.ofList cs) loc lines (spaces ys) else none := by
  have a : args (quote :: Expression.Literal.text cs closed ys) =
      quote :: Expression.Literal.text cs closed (args ys) := congrArg Prod.fst span.split
  have b : rest (quote :: Expression.Literal.text cs closed ys) = rest ys := by rw [rest,span.split]
  have drop : (Expression.Literal.text cs closed (args ys)).drop cs.length = ending closed (args ys) := by
    unfold Expression.Literal.text
    simp
  have first := (Expression.Literal.fields span).1
  rw [clause,a,b,Spec.inputRequest]
  simp only [first,List.length_map,drop,Expression.Literal.raw]
  cases closed with
  | false => rw [span.final rfl];rfl
  | true =>
    rw [ite_eq_left (by rfl),separator,trimmed valid,sameRest valid]
    simp [ending,quote]
    split
    · rename_i tail eq;rw [eq];cases e : Spec.targets (spaces tail) <;> simp [e]
    · rename_i tail eq;rw [eq];cases e : Spec.targets (spaces tail) <;> simp [e]
    · rename_i a b
      split
      · exact False.elim (a _ (by assumption))
      · exact False.elim (b _ (by assumption))
      · rfl

def marker (question : Bool) : UInt8 := if question then 59 else 44
def message (prompt : String) (question : Bool) := if question then prompt ++ "? " else prompt

theorem afterMark (q : Bool) (input : Input r (.char (Char.ofNat (marker q).toNat) :: ys)) :
    Input r (spaces ys) ∧ separator prompt loc lines (.char (Char.ofNat (marker q).toNat) :: ys) =
      request (message prompt q) loc lines (spaces ys) := by
  obtain ⟨after',used,e⟩ := input.punct (by cases q <;> decide)
  refine ⟨after',?_⟩
  rw [separator,e,request,trimmed input.toTail.toTokens.tail,used.next]
  cases q <;> rfl

/-! Read the prompt without emitting any characters. The first quote ends the scan and the line terminator without a closing quote leads to syntax error. -/

section
open Expression (Path extendStep)
open Entry (compared compared_eq get_compared read_put)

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

end

/-! The optional prompt occupies a contiguous part of the unmodified statement. X3 remembers its first character while X5 finds its end. -/

open Expression (Path)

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
