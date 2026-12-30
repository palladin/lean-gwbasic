import GWBasic.Proofs.Text.Expression.Symbols.Letters

/-! A name is scanned in full even when only the first forty characters are significant. -/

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


abbrev spelling (i : Fin 26) (cs : List Char) := initial i :: cs
abbrev source (i : Fin 26) (cs : List Char) := text (spelling i cs)
def name (i : Fin 26) (cs : List Char) := String.ofList ((spelling i cs).take 40)

structure Name (r : Fragment) (i : Fin 26) (cs : List Char) (xs : Code) : Prop where
  tail : Tail r xs
  aligned : Aligned xs
  endByte : ¬ letterByte (head xs)
  bytes : ∀ d ∈ spelling i cs, d.toNat ≤ 126 ∧ letterByte d.toNat.toUInt8
  split : args (source i cs xs) = source i cs (args xs)
  next : rest (source i cs xs) = rest xs
  read : Spec.identifier (args (source i cs xs)) = (String.ofList (spelling i cs),args xs)
  plain : ¬Spec.textKeywords.contains (String.ofList (spelling i cs)) = true

theorem alpha (i : Fin 26) : (initial i).isAlpha := (by decide +kernel : ∀ i : Fin 26, (initial i).isAlpha) i

theorem scan (h : Input r xs) (a : Defaults.alpha (head xs)) :
    ∃ i cs ys, xs = source i cs ys ∧ Name r i cs ys := by
  obtain ⟨_,j,hi,_,used,_⟩ := Defaults.goodLetter h.toTail h.aligned a
  let i : Fin 26 := ⟨j,hi⟩
  have sm : (initial i).toNat ≤ 126 := by rw [initial,Defaults.code i.isLt];omega
  have start := used.start
  subst xs
  obtain ⟨cs,ys,rfl,word,aligned,sep⟩ := h.aligned.name (alpha i) sm
  have all : ∀ d ∈ spelling i cs, wordChar d := by
    intro d mem
    rcases List.mem_cons.mp mem with rfl|m
    · simp [wordChar,alpha]
    exact word d m
  obtain ⟨tail,hi,next,chars⟩ := letters (cs:=spelling i cs) (xs:=ys) h.toTail all
  have found : Spec.identifier (args (source i cs ys)) = (String.ofList (spelling i cs),args ys) := by
    rw [hi]
    exact Statement.spelled all sep.split
  refine ⟨i,cs,ys,rfl,tail,aligned,stop tail.toTokens sep,chars,hi,next,found,?_⟩
  have no := Expression.ordinary h.aligned sm
  change ¬Spec.textKeywords.contains (Spec.identifier (args (source i cs ys))).1 = true at no
  rw [found] at no
  exact no

theorem Name.used (h : Name r letter cs xs) : Consumed (source letter cs xs) xs := by
  refine ⟨?_,?_,h.next.symm,Taken.text (cs:=spelling letter cs) (fun d m => (h.bytes d m).1) rfl h.split⟩
  · rw [h.split]
    simp [source,text,spelling];omega
  · change size xs < (packed (text _ xs)).length
    rw [packedText,List.length_append]
    simp [spelling,size]

theorem Name.legal (h : Name r letter cs xs) :
    0 < (name letter cs).length ∧ (name letter cs).length ≤ 40 ∧
      ∀ ch ∈ (name letter cs).toList, ch.toNat ≤ 126 := by
  simp only [name,String.length_ofList,String.toList_ofList,List.length_take]
  refine ⟨by simp [spelling];omega,by omega,?_⟩
  exact fun ch m => (h.bytes _ (List.mem_of_mem_take m)).1

end GWBasic.Proofs.Text.Expression.Symbols
