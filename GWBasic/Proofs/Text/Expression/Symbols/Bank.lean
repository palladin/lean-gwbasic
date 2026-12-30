import GWBasic.Proofs.Text.Expression.Symbols.Fixed

/-! Read the original letter from program memory and verify the resulting numeric slot address. -/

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


theorem slots (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix) n xs pc s m) :
    SavedSlots m.data ctx.p (ctx.slots ptr dim sym) := by
  intro i v mem
  exact h.stack.native.saved _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append_left _ mem)))

theorem bank (h : Top w env shadow r loc lines last target
      (ctx.stack ptr false sym []) n xs textpc%L.skipNameSpace_40 s m)
    (id : Label r last ptr sym) (scalar : (sym.scalar []).isSome)
    (width : s.get .X15 = tag sym.kind) (gas : Nat) :
    ∃ (i : Fin 26) (ty : NumericType), sym.scalar [] = some ⟨initial i,ty⟩ ∧
      ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last target
        (ctx.stack ptr false sym []) n xs textpc%L.nameResolved t u ∧
        t.get .X19 = .ofNat 64 (slot i ty) ∧ t.get .X15 = Entry.Packed.width ty ∧
        Console.cycle .terminal (gas+12) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨letter,cs,name⟩ := id.first
  obtain ⟨len,typed⟩ := (scalarTest sym).mp scalar
  rw [←String.length_toList,name,List.length_cons] at len
  have : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst cs
  obtain ⟨ty,kind⟩ := Option.isSome_iff_exists.mp typed
  have val : sym.scalar [] = some ⟨initial letter,ty⟩ := by rw [Symbol.scalar,name,kind];rfl
  rw [kind] at width
  have saved := (slots h (ctx.p+32) (.ofNat 64 ptr) (by simp [Context.slots])).2.2
  obtain ⟨buf,_,le,fit⟩ := id.read h.source h.active.toLive
  rw [Variables.chars,name,List.map_cons,List.map_nil] at buf
  obtain ⟨b,hb,kb,eb⟩ := Calls.one h.machine (Space.live h) .X20 32 saved (gas+11)
  obtain ⟨a,ha,ka,ea⟩ := Binary.lowLoad (reg:=.X20) (off:=.X20) hb
    (by rw [get_put,ite_eq_left rfl]) (by omega) (bytesAt.cons.mp buf).1 (gas+10)
  let t := (s.put .X20 (.ofNat 64 ptr)).put .X20 (CPU.widen (initial letter).toNat.toUInt8)
  have f : Frame s t [.X19,.X20] := (Frame.refl.put (by decide)).put (by decide)
  obtain ⟨z,fz,result,path⟩ := fixedPath ty (letter:=letter) (s:=t) (by simp [t,get_put])
    ((f.reg _ (by decide)).trans width)
  obtain ⟨g,u,low,hu,ku,eu⟩ := ha.walk path gas
  have fr := f.trans fz
  exact ⟨letter,ty,val,g,z,u,low,h.move fr hu (kb.trans (ka.trans ku)),result,
    (fr.reg _ (by decide)).trans width,eb.trans (ea.trans eu)⟩

end GWBasic.Proofs.Text.Expression.Symbols
