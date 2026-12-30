import GWBasic.Proofs.Text.Expression.Symbols.Scalar

/-! A nested call may change variables. The name used by its caller is still in the original line. -/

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

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}

open Interactive.Entry (leading)
variable {ctx : Context st dst ret}

open Temps (skipCost)
open Spec.Expression (indices closing)
variable {ptr : Nat} {done : Action.Done (List Nat × Code)}


def location (r : Fragment) (last ptr : Nat) (sym : Symbol) : Prop :=
  ∃ pre post, Statement.code r.origin = pre ++ Variables.chars sym.name ++ post ∧
    ptr + (Variables.chars sym.name).length + post.length = last

structure Label (r : Fragment) (last ptr : Nat) (sym : Symbol) : Prop where
  address : location r last ptr sym
  small : 0 < sym.name.length ∧ sym.name.length ≤ 40
  chars : ∀ ch ∈ sym.name.toList, ch.toNat ≤ 126
  first : ∃ i : Fin 26, ∃ ds, sym.name.toList = initial i :: ds

theorem label (input : Input r (source letter cs xs)) (id : Name r letter cs xs)
    (fit : (packed (source letter cs xs)).length ≤ last) :
    Label r last (start last letter cs xs) (symbol env letter cs xs) :=
  by
    obtain ⟨len,le,letters⟩ := id.legal
    refine ⟨?_,⟨len,le⟩,letters,⟨letter,(cs.take 39),?_⟩⟩
    · obtain ⟨pre,e⟩ := input.suffix.trans r.suffix
      let tail := bytes ((spelling letter cs).drop 40) ++ packed xs
      refine ⟨packed pre,tail,?_,?_⟩
      · change packed r.origin.encoded.body = _
        rw [←e,packed,List.flatMap_append,List.append_assoc]
        have eq := packedText (spelling letter cs) xs
        rw [show (source letter cs xs).flatMap tokenBytes = _ from eq]
        simp only [Variables.chars,symbol,name,String.toList_ofList,tail,bytes,←List.append_assoc,
          ←List.map_append,List.take_append_drop]
      · change last - (packed (source letter cs xs)).length + _ + _ = last
        rw [packedText,List.length_append,List.length_map] at fit ⊢
        simp only [symbol,name,Variables.chars,String.toList_ofList,List.length_take,bytes,
          tail,List.length_append,List.length_map,List.length_drop]
        omega
    · simp [symbol,name,spelling]

theorem original (src : SourceAt w shadow r s loc lines last)
    (live : Live w env shadow pc s m p) :
    ∃ a, bytesAt s a (Statement.code r.origin) ∧ 1024 ≤ a ∧
      a + (Statement.code r.origin).length = last ∧ last < 63600 := by
  cases src with
  | direct buf =>
    refine ⟨61440,(bytesAt.append.mp buf).1,by decide,rfl,?_⟩
    have := Statement.code_bound r.origin
    unfold Fragment.stop;omega
  | @stored pre post pos =>
    have row := live.recordAt pos
    have buf := (bytesAt.append.mp (bytesAt.append.mp row.bytes).1).2
    have fits := row.fits
    rw [Entry.Store.Extended.record_length] at fits
    have lower : 1024 ≤ Control.address pre := Nat.le_add_right _ _
    exact ⟨Control.address pre + 2,buf,by omega,rfl,by unfold Control.stop;omega⟩

theorem Label.read (id : Label r last ptr sym) (src : SourceAt w shadow r s loc lines last)
    (live : Live w env shadow pc s m p) :
    bytesAt s ptr (Variables.chars sym.name) ∧ 1024 ≤ ptr ∧ ptr + sym.name.length ≤ last ∧ last < 63600 := by
  obtain ⟨a,buf,lo,eq,hi⟩ := original src live
  obtain ⟨pre,post,body,pos⟩ := id.address
  rw [body,List.length_append,List.length_append] at eq
  rw [body] at buf
  have chars := (bytesAt.append.mp (bytesAt.append.mp buf).1).2
  rw [show a+pre.length = ptr by omega] at chars
  have : (Variables.chars sym.name).length = sym.name.length := by simp [Variables.chars,String.length_toList]
  exact ⟨chars,by omega,by omega,hi⟩

end GWBasic.Proofs.Text.Expression.Symbols
