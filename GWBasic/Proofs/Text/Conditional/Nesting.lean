import GWBasic.Proofs.Text.Conditional.Source

/-! Prove the two nesting tests and the update of the IF depth held in X6. -/

namespace GWBasic.Proofs.Text.Conditional

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas encoded read_put compared compared_ge leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}

open Control (Active Live SourceAt Tail Tokens)
open Expression (Input)
open Control.Path (exec more)
open Statement (Rest)
variable {i n : Nat} {b : UInt8} {r : Fragment} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Spec.Parser (skipSeparators)
open Spec (Token Keyword Value)
open Screen (Aligned)
open Interactive.Entry.Flow (space_free reference_none)
open Interactive.Entry.Packed (Holds)
open Spec.Session (lift)
open Interactive.Entry (get_compared)
open Interactive.Entry.Flow (head_cons Shape ContextMode)
open Interactive.Entry.Store.Extended (width tag tag_ok)
open Expression (extendStep)
open Expression renaming Path → Steps
variable {x : Token} {q : ContextMode} {c : Char}
variable {value : Value} {key : Keyword}
open Interactive.Entry.Flow.Conditional (depth found alternative_cons depth_le)

verify_text L.findElse .. L.elseArm

theorem nesting (a : Tokens (x::xs)) (cur : Cursor stop (packed (x::xs)) s)
    (count : s.get .X6 = .ofNat 64 n) (bound : n ≤ 65535) :
    ∃ t, Steps 10 textpc%L.findElse s (if found n x then textpc%L.elseArm else textpc%L.skipArm) t ∧
      Frame s t [.X6] ∧ t.get .X6 = .ofNat 64 (depth n x) := by
  have cmp (key : Keyword) : s.get .X1 = CPU.widen (keywordByte key) ↔ x = .keyword key := by
    have val : s.get .X1 = CPU.widen (head (x::xs)) := cur.head
    rw [val,head_cons,Entry.Scan.byte_eq]
    exact tagKeyword a
  have nz : s.get .X1 ≠ 0 := by
    have val : s.get .X1 = CPU.widen (head (x::xs)) := cur.head
    rw [val,head_cons]
    exact mt (Entry.Scan.byte_eq (v:=0)).mp (tag_ok a.ok).1
  have start : s.get .X1 = 139 ↔ x = .keyword .branch := cmp .branch
  have finish : s.get .X1 = 161 ↔ x = .keyword .otherwise := cmp .otherwise
  have p := steps% L.findElse .. L.findElse_4 from s
  rw [ite_eq_right (by simp [compared_eq];exact nz)] at p
  have q := extendStep (extendStep p (textstep%L.findElse_8 _)) (textstep%L.findElse_12 _)
  by_cases first : x = .keyword .branch
  · subst x
    rw [ite_eq_right (by simp [compared_eq,get_compared,start.mpr rfl])] at q
    have path := extendStep (extendStep (extendStep q (textstep%L.findElse_16 _))
      (textstep%L.testElse _)) (textstep%L.testElse_4 _)
    rw [ite_eq_left (by simp [compared_eq,get_put,get_compared,start.mpr rfl])] at path
    rw [ite_eq_right (by simp [found] : ¬found n (.keyword .branch))]
    refine ⟨_,path.extend (by decide),?_,?_⟩
    · keep_registers
    simp [get_put,get_compared,count,depth,BitVec.ofNat_add]
  rw [ite_eq_left (by simp [compared_eq,get_compared];exact mt start.mp first)] at q
  have r := extendStep (extendStep q (textstep%L.testElse _)) (textstep%L.testElse_4 _)
  by_cases last : x = .keyword .otherwise
  · subst x
    rw [ite_eq_right (by simp [compared_eq,get_compared,finish.mpr rfl])] at r
    have path := extendStep (extendStep r (textstep%L.testElse_8 _)) (textstep%L.testElse_12 _)
    cases n with
    | zero =>
      rw [ite_eq_left (by simp [compared_eq,get_compared,count])] at path
      rw [ite_eq_left (by decide : found 0 (.keyword .otherwise))]
      refine ⟨_,path.extend (by decide),?_,?_⟩
      · keep_registers
      simp [get_compared,count,depth]
    | succ n =>
      have nz' : s.get .X6 ≠ 0 := by
        rw [count,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        change n+1 ≠ 0
        omega
      rw [ite_eq_right (by simp [compared_eq,get_compared];exact nz')] at path
      rw [ite_eq_right (by simp [found] : ¬found (n+1) (.keyword .otherwise))]
      have done := extendStep path (textstep%L.testElse_16 _)
      refine ⟨_,done.extend (by decide),?_,?_⟩
      · keep_registers
      simp [get_put,get_compared,count,depth,BitVec.ofNat_add,BitVec.add_sub_cancel]
  rw [ite_eq_left (by simp [compared_eq,get_compared];exact mt finish.mp last)] at r
  rw [ite_eq_right (by simp [found,last] : ¬found n x)]
  refine ⟨_,r.extend (by decide),?_,?_⟩
  · keep_registers
  simp [get_compared,count,depth,first,last]

end GWBasic.Proofs.Text.Conditional
