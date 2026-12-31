import GWBasic.Proofs.Text.Expression.Symbols.Letters

/-! A name is scanned in full even when only the first forty characters are significant. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Tail)
open Interactive.Entry.Flow (packed head size)
open Kraken.AArch64 (MachineData MachineState)
open Statement (Fragment)
open Spec (Code wordChar)
open Screen (Aligned)

variable {next : Int64} {m : MachineState} {d : MachineData} {a i j : Nat} {r : Fragment}
  {xs ys : Code} {cs : List Char} {letter : Fin 26}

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
