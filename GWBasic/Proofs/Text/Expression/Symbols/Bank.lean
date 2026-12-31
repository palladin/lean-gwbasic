import GWBasic.Proofs.Text.Expression.Symbols.Location
import GWBasic.Proofs.Text.Expression.Binary.Indexed

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put compared_eq get_compared)
open Kraken.AArch64 (MachineState)
open Statement (Fragment)
open Spec (Code Datum Symbol NumericType)
open Calls (Space SavedSlots)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst target : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas n a i j p last : Nat}
  {r : Fragment} {xs : Code} {cs : List Char} {b : UInt8} {letter : Fin 26} {st : Stack} {v : Datum}
  {k : Success} {sym : Symbol} {ix : List Nat} {ret : Int64} {dim : Bool} {ctx : Context st dst ret}
  {ptr : Nat}

/-! Calculate an address in one of the three fixed numeric banks for A through Z. -/

section
open Entry.Packed (width)

verify_text L.skipNameSpace_48 .. L.fixedSlot_4

theorem fixedPath (k : NumericType)
    (byte : s.get .X20 = CPU.widen (initial letter).toNat.toUInt8)
    (typed : s.get .X15 = width k) :
    ∃ t, Frame s t [.X19,.X20] ∧ t.get .X19 = .ofNat 64 (slot letter k) ∧
      Path 10 textpc%L.skipNameSpace_48 s textpc%L.nameResolved t := by
  have sub : s.get .X20 - 65 = .ofNat 64 letter.val := by
    rw [byte]
    exact (by decide +kernel : ∀ j : Fin 26, CPU.widen (initial j).toNat.toUInt8 - 65 = .ofNat 64 j.val) letter
  have p := steps% L.skipNameSpace_48 .. L.skipNameSpace_60 from s
  simp only [compared_eq,get_put,reduceCtorEq,ite_false,typed,sub] at p
  cases k
  case integer =>
    rw [ite_eq_left (by decide)] at p
    have path := extendStep (extendStep p (textstep%L.fixedSlot _)) (textstep%L.fixedSlot_4 _)
    refine ⟨_,by keep_registers,?_,path.extend (by decide)⟩
    simp only [get_put,ite_true,get_compared,reduceCtorEq,ite_false,typed]
    generalize letter = l
    revert l;decide +kernel
  all_goals
    rw [ite_eq_right (by decide)] at p
    have q := extendStep (extendStep (extendStep p (textstep%L.skipNameSpace_64 _))
      (textstep%L.skipNameSpace_68 _)) (textstep%L.skipNameSpace_72 _)
    simp only [compared_eq,get_put,reduceCtorEq,ite_false,get_compared,typed] at q
  case single =>
    rw [ite_eq_left (by decide)] at q
    have path := extendStep (extendStep q (textstep%L.fixedSlot _)) (textstep%L.fixedSlot_4 _)
    refine ⟨_,by keep_registers,?_,path.extend (by decide)⟩
    simp only [get_put,ite_true,get_compared,reduceCtorEq,ite_false,typed]
    generalize letter = l
    revert l;decide +kernel
  case double =>
    rw [ite_eq_right (by decide)] at q
    have path := extendStep (extendStep (extendStep q (textstep%L.skipNameSpace_76 _))
      (textstep%L.fixedSlot _)) (textstep%L.fixedSlot_4 _)
    refine ⟨_,by keep_registers,?_,path.extend (by decide)⟩
    simp only [get_put,ite_true,get_compared,reduceCtorEq,ite_false,typed]
    generalize letter = l
    revert l;decide +kernel

end

/-! Read the original letter from program memory and verify the resulting numeric slot address. -/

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
