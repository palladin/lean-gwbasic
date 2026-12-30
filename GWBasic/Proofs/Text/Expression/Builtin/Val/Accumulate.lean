import GWBasic.Proofs.Text.Expression.Builtin.Val.Word

/-! The high bits of the multiply-add detect overflow as soon as the numeric prefix reaches 65536. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Val

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq compared_ge get_write)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At)
open Spec (Value)
open Interactive.Entry.Reader (chars char_code digit)
open Spec.Expression (valBlank)

variable {s t r : CPU.State} {pc dst : Int64} {gas cost need n j k p : Nat}
  {m u : MachineState} {rs : List XReg} {d e : MachineData} {i : Word}
  {v : Value} {x : String} {bs out tail : List UInt8} {b : UInt8} {neg : Bool}

open Spec.Parser (unsigned)
variable {base acc a : Nat}


theorem advance (h : At n textpc%L.valueSkip s m) (src : Remaining s j (b::bs)) (gas : Nat) :
    ∃ t u, Frame s t [.X2] ∧ At n textpc%L.valueBased t u ∧ Remaining t (j+1) bs ∧
      CPU.PreservesUpper m.data u.data ∧ cycle (gas+1) m = cycle gas u := by
  obtain ⟨u,last,k,eq⟩ := h.step (textstep%L.valueSkip s) gas
  have fit := src.bound
  rw [List.length_cons] at fit
  refine ⟨_,u,Frame.refl.put (by decide),last,⟨by omega,(bytesAt.cons.mp src.data).2,?_,
    fun mem => src.noSpace (List.mem_cons_of_mem _ mem)⟩,k,eq⟩
  rw [get_put,ite_eq_left rfl,src.index,BitVec.ofNat_add];rfl

theorem overflowCheck (num : s.get .X17 = BitVec.ofNat 64 acc)
    (bound : acc < 2^64) :
    ∃ t, Frame s t [.X0] ∧ Path 3 textpc%L.valueAccumulate_12 s
      (if acc < 65536 then textpc%L.valueSkip else textpc%L.overflow) t := by
  let t := s.put .X0 (s.get .X17 >>> 16)
  have size : (t.get .X0).toNat = acc / 65536 := by
    rw [get_put,ite_eq_left rfl,num,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound,Nat.shiftRight_eq_div_pow]
  have zero : t.get .X0 = 0 ↔ acc < 65536 := by
    rw [← BitVec.toNat_inj,size];change acc / 65536 = 0 ↔ _;omega
  have path := steps% L.valueAccumulate_12 .. L.valueAccumulate_16 from s
  change Path 2 _ s (if _ then _ else _) t at path
  by_cases small : acc < 65536
  · rw [ite_eq_left small]
    rw [ite_eq_right (by simp;exact zero.mpr small)] at path
    exact ⟨t,Frame.refl.put (by decide),extendStep path (textstep%L.valueAccumulate_20 _)⟩
  · rw [ite_eq_right small]
    rw [ite_eq_left (by simp;exact mt zero.mp small)] at path
    exact ⟨t,Frame.refl.put (by decide),path.extend (by decide)⟩

theorem accumulate (h : At n textpc%L.valueAccumulate_8 s m) (data : Acc s base acc)
    (src : Remaining s j (b::bs)) (digit : s.get .X19 = BitVec.ofNat 64 a) (lt : a < base)
    (fuel : need+16*bs.length+21 ≤ gas)
    (cont : ∀ {s m g}, At n textpc%L.valueBased s m → Acc s base (acc*base+a) →
      Remaining s (j+1) bs → need+16*bs.length+16 ≤ g →
      Parsed n need g s m false (fromBase base (acc*base+a) bs)) :
    Parsed n need gas s m false (fromBase base (acc*base+a) bs) := by
  have bound : acc*base+a < 2^64 := by
    have := data.fit;rcases data.valid with rfl|rfl <;> omega
  obtain ⟨k,rfl⟩ := splitGas gas 4
  let q := s.put .X17 (s.get .X17 * s.get .X8 + s.get .X19)
  have fq : Frame s q [.X17] := Frame.refl.put (by decide)
  have eq : q.get .X17 = .ofNat 64 (acc*base+a) := by
    simp [q,get_put,data.num,data.radix,digit,BitVec.ofNat_add,BitVec.ofNat_mul]
  obtain ⟨r,fr,p⟩ := overflowCheck eq bound
  have path := (Path.step (textstep%L.valueAccumulate_8 s)).add p
  obtain ⟨g,u,le,last,upper,run⟩ := h.walk path k
  have ft : Frame s r [.X0,.X17] := (fq.weaken (by decide)).trans (fr.weaken (by decide))
  by_cases small : acc*base+a < 65536
  · rw [ite_eq_left small] at last
    obtain ⟨l,rfl⟩ := splitGas g 1
    obtain ⟨t,w,fw,after,next,kw,ew⟩ := advance last (src.keep ft) l
    have result : Acc r base (acc*base+a) :=
      ⟨data.valid,(ft.reg _ (by decide)).trans data.radix,small,(fr.reg _ (by decide)).trans eq,
        (ft.reg _ (by decide)).trans data.tag,(ft.reg _ (by decide)).trans data.sign⟩
    exact (cont after (result.keep fw) next (g:=l) (by omega)).pre
      ((Memory.frame ft).trans (.frame fw)) (upper.trans kw) (run.trans ew)
  · rw [ite_eq_right small] at last
    have enough := monotone (base:=base) (by have := data.valid;omega) bs (acc*base+a)
      (fun mem => src.noSpace (List.mem_cons_of_mem _ mem))
    rw [fromBase,ite_eq_left (by omega)]
    exact .error (g:=g) (by omega) (.frame ft) last upper (ft.reg _ (by decide)) run

end GWBasic.Proofs.Text.Expression.Builtin.Val
