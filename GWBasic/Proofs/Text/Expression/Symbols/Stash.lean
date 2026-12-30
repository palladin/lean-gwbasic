import GWBasic.Proofs.Text.Expression.Symbols.Type
import GWBasic.Proofs.Text.Expression.Calls.Remember

/-! Recording the name length and type leaves the return addresses and both index slots intact. -/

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


def Retained (d e : MachineData) (p off : Nat) :=
  ∀ i v, i+8 ≤ 262144 → (i+8 ≤ p+off ∨ p+off+8 ≤ i) → Slot d i v → Slot e i v

theorem Saved.write (h : Saved d p s) (hi : p+96 ≤ 262144)
    (keep : Retained d e p i) (off : i = 48 ∨ i = 56) : Saved e p s :=
  ⟨keep _ _ (by omega) (by omega) h.outer,keep _ _ (by omega) (by omega) h.back,
    keep _ _ (by omega) (by omega) h.two,keep _ _ (by omega) (by omega) h.stack,
    keep _ _ (by omega) (by omega) h.start,keep _ _ (by omega) (by omega) h.mode,
    keep _ _ (by omega) (by omega) h.first,keep _ _ (by omega) (by omega) h.second⟩

structure Header (d : MachineData) (p : Nat) (s : CPU.State) (sym : Symbol) : Prop
    extends Saved d p s where
  length : Slot d (p+48) (.ofNat 64 sym.name.length)
  width : Slot d (p+56) (tag sym.kind)

open Interactive.Entry (leading)

theorem stash (h : At n textpc%L.nameSuffix t m) (sp : Space m.data p)
    (saved : Saved m.data p s) (hi : p+96 ≤ 262144) (id : Name r letter cs xs)
    (cur : Cursor last (packed xs) t)
    (width : t.get .X15 = Entry.Packed.width (defaultType env letter))
    (len : t.get .X20 = .ofNat 64 (name letter cs).length) (gas : Nat) :
    ∃ g r u, gas ≤ g ∧ Frame t r changes ∧
      At n textpc%L.skipNameSpace_8 r u ∧ Space u.data p ∧
      Header u.data p s (symbol env letter cs xs) ∧ Cursor last (packed (spaces (after xs))) r ∧
      r.get .X15 = tag (symbol env letter cs xs).kind ∧ Calls.Preserved (p+96) m.data u.data ∧
      Console.cycle .terminal (gas+18+leading (packed (after xs))*5) (.running none m) =
        Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,hb,sb,kb,length,before,eb⟩ :=
    Calls.saveWord h sp (.reg .X20) 48 (by omega) hi (gas+1+16+leading (packed (after xs))*5)
  obtain ⟨j,a,v,le,fa,hv,cursor,val,kv,ev⟩ := setType hb id cur width (gas+1)
  have old := (saved.write hi before (.inl rfl)).keep sb hi kv
  obtain ⟨l,rfl⟩ := splitGas j 1
  obtain ⟨u,last',su,ku,w,ku',eu⟩ :=
    Calls.saveWord hv (sb.keep kv) (.reg .X15) 56 (by omega) hi l
  rw [Calls.value,len] at length
  rw [Calls.value,val] at w
  refine ⟨l,a,u,by omega,fa,last',su,⟨old.write hi ku' (.inr rfl),?_,w⟩,cursor,val,
    kb.trans ((Calls.Preserved.upper kv).trans ku),?_⟩
  · have := sp.lower
    exact ku' _ _ (by omega) (by omega) (length.keep (by omega) kv)
  · rw [show gas+18+leading (packed (after xs))*5 = gas+1+16+leading (packed (after xs))*5+1 by omega,
      eb,ev,eu]

end GWBasic.Proofs.Text.Expression.Symbols
