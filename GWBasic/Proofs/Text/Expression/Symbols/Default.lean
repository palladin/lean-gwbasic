import GWBasic.Proofs.Text.Expression.Symbols.Load
import GWBasic.Proofs.Text.Expression.Symbols.Source

/-! The first letter indexes one of 26 default type bytes. A zero selects single precision. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas compared compared_ge get_compared)
open Interactive.Entry.Flow (packed head)
open Kraken.AArch64 (MachineData MachineState)
open Statement (Cursor)
open Spec (Code NumericType)
open Temps (At)

variable {env : Runtime} {s t : CPU.State} {m u : MachineState} {d : MachineData}
  {gas n a j p last : Nat} {xs : Code} {cs : List Char} {b : UInt8} {letter : Fin 26} {k : Success}

verify_text L.lookup_20 .. L.lookup_32
verify_text L.lookup_40 .. L.lookup_44

open Interactive.Entry.Packed (width)
def tag : Option NumericType → Word
  | none => 1
  | some k => width k

theorem bad (h : At n textpc%L.lookup_20 s m) (cur : Cursor last (packed xs) s)
    (test : ¬ Defaults.alpha (head xs)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X0] ∧ At n textpc%L.syntax t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let t := compared (s.put .X0 (s.get .X1 - 65)) .X0 26
  have check : ∀ b : UInt8, ¬Defaults.alpha b → 26 ≤ CPU.widen b - 65 := by decide +kernel
  have p := steps% L.lookup_20 .. L.lookup_28 from s
  rw [ite_eq_left (by rw [compared_ge,get_put,ite_eq_left rfl,decide_eq_true_eq,cur.head];exact check _ test)] at p
  have path : Path 3 textpc%L.lookup_20 s textpc%L.syntax t := p
  obtain ⟨g,u,le,last',kept,eq⟩ := h.walk path gas
  exact ⟨g,t,u,le,(Frame.refl.put (by decide)).cmp,last',kept,eq⟩

theorem defaultKind (h : At n textpc%L.lookup_20 s m) (vars : Variables env s m.data)
    (cur : Cursor last (packed (source letter cs xs)) s) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X0,.X19,.X15] ∧ At n textpc%L.nextLetter t u ∧
      t.get .X15 = width (defaultType env letter) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have byte : s.get .X1 = CPU.widen (initial letter).toNat.toUInt8 := cur.head
  have sub : s.get .X1 - 65 = .ofNat 64 letter.val := by
    rw [byte]
    exact (by decide +kernel : ∀ j : Fin 26, CPU.widen (initial j).toNat.toUInt8 - 65 = .ofNat 64 j.val) letter
  have p := steps% L.lookup_20 .. L.lookup_28 from s
  rw [ite_eq_right (by
    simp only [compared_ge,get_put,ite_true,decide_eq_true_eq,sub]
    exact (by decide +kernel : ∀ j : Fin 26, ¬26 ≤ (BitVec.ofNat 64 j.val)) letter)] at p
  have path := extendStep p (textstep%L.lookup_32 _)
  simp only [get_compared,get_put,reduceCtorEq,ite_false] at path
  let a := (compared (s.put .X0 (s.get .X1 - 65)) .X0 26).put .X19 (s.get .X25 + 912)
  have fa : Frame s a [.X0,.X19,.X15] := by unfold a;keep_registers
  obtain ⟨g,b,le,hb,kb,eb⟩ := h.walk path (gas+3)
  have addr : a.get .X19 + a.get .X0 = .ofNat 64 (912+letter.val) := by
    have base : s.get .X25 = 0 := h.rep.safe.base
    simp only [a,get_put,get_compared,sub,base,BitVec.ofNat_add,ite_true,reduceCtorEq,ite_false];rfl
  have value : a.read (.ofNat 64 (912+letter.val)) =
      if env.doubles.contains (initial letter) then 8 else 0 := vars.types letter
  obtain ⟨d,rfl⟩ := splitGas g 1
  obtain ⟨u,hu,ku,eu⟩ := lowLoad (base:=.X19) (off:=.X0) (reg:=.X15) hb addr (by omega) value d
  obtain ⟨l,rfl⟩ := splitGas d 2
  obtain ⟨y,hy,ky,ey⟩ := hu.step (textstep%L.lookup_40 _) (l+1)
  rw [eb,eu,ey]
  cases test : env.doubles.contains (initial letter) with
  | true =>
    rw [test] at hy
    simp only [ite_true,get_put] at hy
    exact ⟨l+1,_,y,by omega,fa.put (by decide),hy,by rw [get_put,ite_eq_left rfl,defaultType,test];rfl,
      kb.trans (ku.trans ky),rfl⟩
  | false =>
    rw [test] at hy
    simp only [Bool.false_eq_true,ite_false,get_put,ite_true] at hy
    obtain ⟨z,hz,kz,ez⟩ := hy.step (textstep%L.lookup_44 _) l
    exact ⟨l,_,z,by omega,(fa.put (by decide)).put (by decide),hz,
      by rw [get_put,ite_eq_left rfl,defaultType,test];rfl,kb.trans (ku.trans (ky.trans kz)),ez⟩

end GWBasic.Proofs.Text.Expression.Symbols
